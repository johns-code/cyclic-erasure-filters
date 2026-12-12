import Std

/-!
# A seven-cell Frobenius update

The low and high pairs of a nibble are the two physical F4 coordinates.
Each pair encodes a+bα as a+2b, where α²=α+1. No external library,
native evaluation, or extra mathematical axioms are needed.
-/

namespace SevenCell

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Cell := Fin 16
def nibble (n : Nat) : Cell := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def plus (x y : Cell) : Cell := nibble (x.val ^^^ y.val)

def fieldSquare (x : Nat) : Nat := if x < 2 then x else x ^^^ 1
def timesAlpha (x : Nat) : Nat := (2*x) ^^^ (if x < 2 then 0 else 7)
def timesAlphaSq (x : Nat) : Nat := timesAlpha x ^^^ x
def pack (x y : Nat) : Cell := nibble (x + 4*y)

def frobenius (v : Cell) : Cell :=
  pack (fieldSquare (v.val % 4)) (fieldSquare (v.val / 4))

/-- The matrix B = [[α,1],[1,α²]]. -/
def project (v : Cell) : Cell :=
  let x := v.val % 4
  let y := v.val / 4
  pack (timesAlpha x ^^^ y) (x ^^^ timesAlphaSq y)

def localStep (v w : Cell) : Cell := plus (frobenius v) (project (frobenius w))

/-- P has kernel-line and image-line columns (1,α), (1,α²), respectively. -/
def toPhysical (v : Cell) : Cell :=
  let u := v.val % 4
  let w := v.val / 4
  pack (u ^^^ w) (timesAlpha u ^^^ timesAlphaSq w)

def fromPhysical (v : Cell) : Cell :=
  let x := v.val % 4
  let y := v.val / 4
  pack (timesAlphaSq x ^^^ y) (timesAlpha x ^^^ y)

/-- The companion matrix [[0,1],[1+z,0]] acts after coefficient squaring. -/
def companionStep (v w : Cell) : Cell :=
  pack (fieldSquare (v.val / 4))
    (fieldSquare (v.val % 4) ^^^ fieldSquare (w.val % 4))

theorem basis_inverse : ∀ v : Cell,
    fromPhysical (toPhysical v) = v ∧ toPhysical (fromPhysical v) = v := by decide

theorem companion_conjugacy : ∀ v w : Cell,
    localStep (toPhysical v) (toPhysical w) = toPhysical (companionStep v w) := by decide

/-- Arithmetic identity in the original cell basis, for three arbitrary nibbles. -/
theorem local_two : ∀ v w u : Cell,
    localStep (localStep v w) (localStep w u) = plus v w := by decide

def tick {ι : Type} (prev : ι → ι) (x : ι → Cell) (i : ι) : Cell :=
  localStep (x i) (x (prev i))
def difference {ι : Type} (prev : ι → ι) (x : ι → Cell) (i : ι) : Cell :=
  plus (x i) (x (prev i))

theorem two_ticks {ι : Type} (prev : ι → ι) (x : ι → Cell) :
    tick prev (tick prev x) = difference prev x := by
  funext i
  exact local_two (x i) (x (prev i)) (x (prev (prev i)))

def run {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => f (run f n x)

private theorem paired {α : Type} (f g : α → α) (h : ∀ x, f (f x) = g x) :
    ∀ (n : Nat) (x : α), run f (2*n) x = run g n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [Nat.mul_succ]
    change f (f (run f (2*n) x)) = g (run g n x)
    rw [ih, h]

theorem even_ticks {ι : Type} (prev : ι → ι) (n : Nat) (x : ι → Cell) :
    run (tick prev) (2*n) x = run (difference prev) n x :=
  paired _ _ (two_ticks prev) n x

def bit (v : Cell) (k : Fin 4) : Bool := v.val.testBit k.val
private theorem bit_plus : ∀ (a b : Cell) (k : Fin 4),
    bit (plus a b) k = Bool.xor (bit a k) (bit b k) := by decide
private theorem cell_ext : ∀ (a b : Cell), (∀ k, bit a k = bit b k) → a = b := by decide

def binDiff {ι : Type} (p : ι → ι) (w : ι → Bool) (i : ι) : Bool :=
  Bool.xor (w i) (w (p i))

private theorem bit_run {ι : Type} (p : ι → ι) (x : ι → Cell) (k : Fin 4) (n : Nat) :
    (fun i => bit (run (difference p) n x i) k) = run (binDiff p) n (fun i => bit (x i) k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    change bit (plus _ _) k = Bool.xor _ _
    rw [bit_plus]
    exact congr (congrArg Bool.xor (congrFun ih i)) (congrFun ih (p i))

inductive Site7 where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6
  deriving DecidableEq

open Site7
def prev7 : Site7 → Site7
  | s0 => s6 | s1 => s0 | s2 => s1 | s3 => s2
  | s4 => s3 | s5 => s4 | s6 => s5

local infixl:65 " ⊻ " => Bool.xor
def parity (w : Site7 → Bool) : Bool :=
  w s0 ⊻ w s1 ⊻ w s2 ⊻ w s3 ⊻ w s4 ⊻ w s5 ⊻ w s6
def Even (x : Site7 → Cell) : Prop := ∀ k, parity (fun i => bit (x i) k) = false

private def rows (a b c d e f g : Bool) : Site7 → Bool
  | s0 => a | s1 => b | s2 => c | s3 => d | s4 => e | s5 => f | s6 => g
private theorem rows_eta (w : Site7 → Bool) :
    rows (w s0) (w s1) (w s2) (w s3) (w s4) (w s5) (w s6) = w := by
  funext i
  cases i <;> rfl

private def agree (w y : Site7 → Bool) : Prop :=
  w s0 = y s0 ∧ w s1 = y s1 ∧ w s2 = y s2 ∧ w s3 = y s3 ∧
  w s4 = y s4 ∧ w s5 = y s5 ∧ w s6 = y s6
private instance (w y : Site7 → Bool) : Decidable (agree w y) := by
  unfold agree
  infer_instance
private theorem agree_eq {w y : Site7 → Bool} (h : agree w y) : w = y := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := h
  funext i
  cases i <;> assumption

private def threeTaps (w : Site7 → Bool) (i : Site7) : Bool :=
  w (prev7 i) ⊻ w (run prev7 3 i) ⊻ w (run prev7 5 i)

/-- A kernel-reduced 128-row bit-plane certificate; theorems below lift it to all 2^28 states. -/
private theorem seven_truth : ∀ a b c d e f g : Bool,
    let w := rows a b c d e f g
    parity (binDiff prev7 w) = false ∧
    agree (run (binDiff prev7) 7 w) (fun i => w i ⊻ parity w) ∧
    (parity w = false → agree (run (binDiff prev7) 6 w) (threeTaps w)) := by decide

private theorem seven_lanes (w : Site7 → Bool) :
    parity (binDiff prev7 w) = false ∧
    run (binDiff prev7) 7 w = (fun i => w i ⊻ parity w) ∧
    (parity w = false → run (binDiff prev7) 6 w = threeTaps w) := by
  have h := seven_truth (w s0) (w s1) (w s2) (w s3) (w s4) (w s5) (w s6)
  dsimp only at h
  rw [rows_eta] at h
  exact ⟨h.1, agree_eq h.2.1, fun he => agree_eq (h.2.2 he)⟩

theorem difference_even (x : Site7 → Cell) : Even (difference prev7 x) := by
  intro k
  have h := bit_run prev7 x k 1
  change (fun i => bit (difference prev7 x i) k) = binDiff prev7 (fun i => bit (x i) k) at h
  rw [h]
  exact (seven_lanes _).1

theorem seven_difference_period (x : Site7 → Cell) (h : Even x) :
    run (difference prev7) 7 x = x := by
  funext i
  apply cell_ext
  intro k
  calc
    bit (run (difference prev7) 7 x i) k = _ := congrFun (bit_run prev7 x k 7) i
    _ = bit (x i) k ⊻ parity (fun j => bit (x j) k) :=
      congrFun (seven_lanes (fun j => bit (x j) k)).2.1 i
    _ = bit (x i) k := by rw [h k]; cases bit (x i) k <;> rfl

theorem fourteen_ticks (x : Site7 → Cell) (h : Even x) :
    run (tick prev7) 14 x = x :=
  (even_ticks prev7 7 x).trans (seven_difference_period x h)

/-- The sixth difference, i.e. twelve physical ticks, is a three-tap filter. -/
theorem twelve_ticks_three_taps (x : Site7 → Cell) (h : Even x) (i : Site7) :
    run (tick prev7) 12 x i =
      plus (plus (x (prev7 i)) (x (run prev7 3 i))) (x (run prev7 5 i)) := by
  have ht := even_ticks prev7 6 x
  change run (tick prev7) 12 x = run (difference prev7) 6 x at ht
  rw [ht]
  apply cell_ext
  intro k
  rw [bit_plus, bit_plus]
  exact (congrFun (bit_run prev7 x k 6) i).trans
    (congrFun ((seven_lanes (fun j => bit (x j) k)).2.2 (h k)) i)

theorem twelve_ticks_inverse (x : Site7 → Cell) (h : Even x) :
    difference prev7 (run (tick prev7) 12 x) = x := by
  have ht := even_ticks prev7 6 x
  change run (tick prev7) 12 x = run (difference prev7) 6 x at ht
  rw [ht]
  exact seven_difference_period x h

/-- The image after two updates is exactly the even subspace. -/
theorem two_tick_image (y : Site7 → Cell) :
    (∃ x, run (tick prev7) 2 x = y) ↔ Even y := by
  constructor
  · rintro ⟨x, rfl⟩
    change Even (tick prev7 (tick prev7 x))
    rw [two_ticks]
    exact difference_even x
  · intro h
    refine ⟨run (tick prev7) 12 y, ?_⟩
    exact (two_ticks prev7 _).trans (twelve_ticks_inverse y h)

abbrev Payload := Cell × Cell × Cell × Cell × Cell × Cell

def payload (x : Site7 → Cell) : Payload :=
  (x s0, x s1, x s2, x s3, x s4, x s5)

def appendParity (p : Payload) : Site7 → Cell :=
  let (a,b,c,d,e,f) := p
  fun i =>
    match i with
    | s0 => a | s1 => b | s2 => c | s3 => d | s4 => e | s5 => f
    | s6 => plus (plus (plus (plus (plus a b) c) d) e) f

private theorem parity_last : ∀ a b c d e f g : Bool,
    (a ⊻ b ⊻ c ⊻ d ⊻ e ⊻ f ⊻ g = false) ↔ (a ⊻ b ⊻ c ⊻ d ⊻ e ⊻ f = g) := by decide

theorem payload_roundtrip (p : Payload) : payload (appendParity p) = p := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  rfl

theorem append_even (p : Payload) : Even (appendParity p) := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  intro k
  simp only [parity, appendParity, bit_plus]
  apply (parity_last _ _ _ _ _ _ _).2
  rfl

theorem parity_roundtrip (x : Site7 → Cell) (h : Even x) :
    appendParity (payload x) = x := by
  funext i
  cases i <;> try rfl
  apply cell_ext
  intro k
  simp only [appendParity, payload, bit_plus]
  exact (parity_last _ _ _ _ _ _ _).1 (h k)

private theorem xor_cancel : ∀ a b c : Bool,
    (a ⊻ b) ⊻ (b ⊻ c) = a ⊻ c := by decide
private theorem bin_square {ι : Type} (p : ι → ι) (w : ι → Bool) :
    binDiff p (binDiff p w) = binDiff (fun i => p (p i)) w := by
  funext i
  exact xor_cancel _ _ _

def prev8 (i : Fin 8) : Fin 8 := ⟨(i.val + 7) % 8, Nat.mod_lt _ (by decide)⟩
private theorem wrap8 : ∀ i : Fin 8, run prev8 8 i = i := by decide
private theorem bin_eight (w : Fin 8 → Bool) : run (binDiff prev8) 8 w = fun _ => false := by
  let p2 := fun i => prev8 (prev8 i)
  let p4 := fun i => p2 (p2 i)
  calc
    run (binDiff prev8) 8 w = run (binDiff p2) 4 w := paired _ _ (bin_square prev8) 4 w
    _ = run (binDiff p4) 2 w := paired _ _ (bin_square p2) 2 w
    _ = binDiff (fun i => p4 (p4 i)) w := bin_square p4 w
    _ = fun _ => false := by
      funext i
      change w i ⊻ w (run prev8 8 i) = false
      rw [wrap8]
      cases w i <;> rfl

theorem sixteen_ticks_zero (x : Fin 8 → Cell) :
    run (tick prev8) 16 x = fun _ => 0 := by
  have ht := even_ticks prev8 8 x
  change run (tick prev8) 16 x = run (difference prev8) 8 x at ht
  rw [ht]
  funext i
  apply cell_ext
  intro k
  exact (congrFun (bit_run prev8 x k 8) i).trans
    ((congrFun (bin_eight (fun j => bit (x j) k)) i).trans (by
      have h : ∀ j : Fin 4, bit (0 : Cell) j = false := by decide
      exact (h k).symm))

def impulse8 (i : Fin 8) : Cell := if i = 0 then 1 else 0

/-- Some input still has a nonzero coordinate at time fifteen. -/
theorem fifteen_ticks_witness : run (tick prev8) 15 impulse8 0 = 7 := by
  have ht := even_ticks prev8 7 impulse8
  change run (tick prev8) 14 impulse8 = run (difference prev8) 7 impulse8 at ht
  change tick prev8 (run (tick prev8) 14 impulse8) 0 = 7
  rw [ht]
  decide

#print axioms basis_inverse
#print axioms companion_conjugacy
#print axioms local_two
#print axioms two_ticks
#print axioms even_ticks
#print axioms difference_even
#print axioms seven_difference_period
#print axioms fourteen_ticks
#print axioms twelve_ticks_three_taps
#print axioms twelve_ticks_inverse
#print axioms two_tick_image
#print axioms payload_roundtrip
#print axioms append_even
#print axioms parity_roundtrip
#print axioms sixteen_ticks_zero
#print axioms fifteen_ticks_witness

end SevenCell
