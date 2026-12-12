import Std

/-!
# Seven-position array repair

A seven-bit coefficient mask represents a polynomial in z. For its action on
even-parity columns, adding 1+z+...+z^6 changes nothing. We use the unique
representative with bit 6 clear. A row contains the three coefficients of
three independent formal columns. Thus the transfer matrix can be verified
without enumerating 2^18 possible inputs for every erasure pattern.

All closed finite checks use kernel reduction. The ordinary Boolean tests
in the JavaScript benchmark do not participate in these proofs.
-/

namespace SevenCellRepair

set_option maxRecDepth 60000
set_option maxHeartbeats 0

structure Three where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

structure Matrix where
  first : Three
  second : Three
  third : Three
  deriving DecidableEq, Repr

def canonical (w : Nat) : Nat :=
  if w < 64 then w else w ^^^ 127

def rotateRaw (distance w : Nat) : Nat :=
  let k := distance % 7
  ((w <<< k) ||| (w >>> (7 - k))) &&& 127

def shift (distance w : Nat) : Nat := canonical (rotateRaw distance w)

def add (a b : Three) : Three :=
  ⟨a.a ^^^ b.a, a.b ^^^ b.b, a.c ^^^ b.c⟩

def rotate (n : Nat) (x : Three) : Three := ⟨shift n x.a, shift n x.b, shift n x.c⟩

def difference (j k : Nat) (x : Three) : Three := add (rotate j x) (rotate k x)

def midpoint (j k l : Nat) : Bool := (2 * j) % 7 == (k + l) % 7

/-- Put the midpoint last if the erased sites form an arithmetic progression. -/
def orderSites (j k l : Nat) : Three :=
  if midpoint j k l then ⟨k,l,j⟩
  else if midpoint k j l then ⟨j,l,k⟩
  else ⟨j,k,l⟩

/-- Factor z^j+z^k as z^s (1+z)^h, with h one of 1, 2, 4. -/
def factors (j k : Nat) : Nat × Nat :=
  let d := (k + 7 - j) % 7
  if d == 1 || d == 2 || d == 4 then (j,d) else (k,7-d)

def inverseParameters (j k l : Nat) : Nat × Nat :=
  let (s,h) := factors j k
  let (t,g) := factors j l
  ((7 - (s+t) % 7) % 7, (7 - (h+g) % 7) % 7)

def twoTaps (j k l : Nat) : Bool :=
  let h := (inverseParameters j k l).2
  h == 1 || h == 2 || h == 4

def powerDifference : Nat → Nat → Nat
  | 0, w => w
  | n+1, w =>
    let u := powerDifference n w
    u ^^^ shift 1 u

/-- Coefficient of the full inverse, including the exceptional midpoint. -/
def orbitInverse (j k l : Nat) : Nat :=
  let (s,h) := inverseParameters j k l
  shift s (powerDifference h 1)

def denominator (j k l w : Nat) : Nat :=
  let v := shift j w ^^^ shift k w
  shift j v ^^^ shift l v

def tapCount (w : Nat) : Nat :=
  let weight := ((List.range 7).filter (fun i => w.testBit i)).length
  min weight (7 - weight)

/-- This two-tap routine is used only for the two sites selected by orderSites. -/
def undoDifferences (j k l : Nat) (x : Three) : Three :=
  let (s,h) := inverseParameters j k l
  add (rotate s x) (rotate (s+h) x)

def ident : Matrix :=
  ⟨⟨1,0,0⟩, ⟨0,1,0⟩, ⟨0,0,1⟩⟩

/-- Coefficients of the three syndrome columns in terms of the erased columns. -/
def syndromeRows (p : Three) : Matrix :=
  ⟨⟨1,1,1⟩, ⟨shift p.a 1, shift p.b 1, shift p.c 1⟩,
   ⟨shift (2*p.a) 1, shift (2*p.b) 1, shift (2*p.c) 1⟩⟩

/-- Compile the XOR/rotation reconstruction, returning its formal input coefficients. -/
def repairRows (p : Three) (s : Matrix) : Matrix :=
  let g := add s.second (rotate p.c s.first)
  let h := add s.third (rotate p.c s.second)
  let u := undoDifferences p.a p.b p.c (add h (rotate p.b g))
  let v := undoDifferences p.b p.a p.c (add h (rotate p.a g))
  ⟨u,v,add (add s.first u) v⟩

theorem order_is_permutation (j k l : Nat) :
    orderSites j k l = ⟨j,k,l⟩ ∨ orderSites j k l = ⟨k,l,j⟩ ∨
      orderSites j k l = ⟨j,l,k⟩ := by
  by_cases h : midpoint j k l = true <;> by_cases h' : midpoint k j l = true <;>
    simp [orderSites, h, h']

theorem inverse_is_correct :
    ∀ j k l : Fin 7, j ≠ k → j ≠ l → k ≠ l →
      let w := orbitInverse j.val k.val l.val
      denominator j.val k.val l.val w = 1 ∧
      tapCount w = (if twoTaps j.val k.val l.val then 2 else 3) := by decide

/-- Encode the six bits of a payload and append its XOR parity as bit six. -/
def physicalWord (x : Fin 64) : Nat :=
  let weight := ((List.range 6).filter (fun i => x.val.testBit i)).length
  x.val ||| ((weight % 2) <<< 6)

def rawPowerDifference : Nat → Nat → Nat
  | 0, w => w
  | n+1, w =>
    let v := rawPowerDifference n w
    v ^^^ rotateRaw 1 v

/-- Direct inverse test on an actual seven-lane bit column; no quotient reductions. -/
def physicalInverseCheck (j k l : Nat) (x : Fin 64) : Bool :=
  let (s,h) := inverseParameters j k l
  let w := physicalWord x
  let v := rotateRaw s (rawPowerDifference h w)
  let u := rotateRaw j v ^^^ rotateRaw k v
  (rotateRaw j u ^^^ rotateRaw l u) == w

/-- Each sorted mask, each choice of output, and every expanded even-parity bit column. -/
theorem physical_inverse :
    ∀ j k l : Fin 7, j < k → k < l → ∀ x : Fin 64,
      physicalInverseCheck j.val k.val l.val x = true ∧
      physicalInverseCheck k.val j.val l.val x = true ∧
      physicalInverseCheck l.val j.val k.val x = true := by decide

theorem selected_are_two_tap :
    ∀ j k l : Fin 7, j < k → k < l →
      let p := orderSites j.val k.val l.val
      twoTaps p.a p.b p.c = true ∧ twoTaps p.b p.a p.c = true := by decide

/-- The full transfer matrix on the three unknown formal columns is the identity. -/
theorem repair_matrix_identity :
    ∀ j k l : Fin 7, j < k → k < l →
      let p := orderSites j.val k.val l.val
      repairRows p (syndromeRows p) = ident := by decide

def patterns : List Three := Id.run do
  let mut result := []
  for j in List.range 7 do
    for k in List.range 7 do
      for l in List.range 7 do
        if j < k && k < l then result := ⟨j,k,l⟩ :: result
  return result

def countTwoTaps (p : Three) : Nat :=
  (twoTaps p.a p.b p.c).toNat + (twoTaps p.b p.a p.c).toNat +
  (twoTaps p.c p.a p.b).toNat

/-- There are 35 unordered erasure masks and 84 two-tap sites among 105 choices. -/
theorem erasure_census :
    patterns.length = 35 ∧ (patterns.map countTwoTaps).sum = 84 := by decide

/-- Interpret a coefficient as a cyclic filter on a column in the quotient. -/
def act (f : Nat) (x : Fin 64) : Nat :=
  if f = 0 then 0
  else if f = 1 then x.val
  else canonical ((List.range 7).foldl
    (fun a i => if f.testBit i then a ^^^ rotateRaw i x.val else a) 0)

def evaluateRow (r : Three) (x y z : Fin 64) : Nat :=
  act r.a x ^^^ act r.b y ^^^ act r.c z

def evaluateMatrix (m : Matrix) (x y z : Fin 64) : Three :=
  ⟨evaluateRow m.first x y z, evaluateRow m.second x y z, evaluateRow m.third x y z⟩

/-- Specializing the symbolic certificate recovers arbitrary erased-column payloads. -/
theorem recover_payload (j k l : Fin 7) (h₁ : j < k) (h₂ : k < l)
    (x y z : Fin 64) :
    let p := orderSites j.val k.val l.val
    evaluateMatrix (repairRows p (syndromeRows p)) x y z = ⟨x.val,y.val,z.val⟩ := by
  dsimp only
  rw [repair_matrix_identity j k l h₁ h₂]
  simp [evaluateMatrix, evaluateRow, ident, act]

#print axioms order_is_permutation
#print axioms selected_are_two_tap
#print axioms inverse_is_correct
#print axioms physical_inverse
#print axioms repair_matrix_identity
#print axioms erasure_census
#print axioms recover_payload

end SevenCellRepair
