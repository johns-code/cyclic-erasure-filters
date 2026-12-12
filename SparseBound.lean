import Std

/-!
For any nonempty product of cyclic differences, an inverse mask of weight w
on n parity lanes must satisfy n - 1 ≤ 2^k w. We keep integer multiplicities
during convolution and reduce coefficients modulo two at the end. Equality to
the identity in the parity quotient means equality of the mask either to the
unit impulse or to its complement. The physical version only assumes the
convolved filter correctly reproduces lane zero on each two-impulse column
supported at zero and one other lane.
-/
namespace SparseBound

/-- The indices wrap around the ends of the list. The sign of the gap is
immaterial since both orientations are included among all possible gaps. -/
def difference (g : Nat) (a : List Nat) : List Nat :=
  List.zipWith (· + ·) a (a.rotateLeft g)

def convolution : List Nat → List Nat → List Nat
  | [], a => a
  | g :: gs, a => difference g (convolution gs a)

def taps (mask : List Bool) : Nat := (mask.map Bool.toNat).sum

def parityMask (a : List Nat) : List Nat := a.map (· % 2)

/-- Exactly the two representatives of the multiplicative identity modulo
the all-ones filter on n = remaining+1 cyclic lanes. -/
def quotientUnit (remaining : Nat) (a : List Nat) : Prop :=
  parityMask a = 1 :: List.replicate remaining 0 ∨
  parityMask a = 0 :: List.replicate remaining 1

private theorem sumAppend (a b : List Nat) :
    (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem sumRotate (a : List Nat) (g : Nat) :
    (a.rotateLeft g).sum = a.sum := by
  simp only [List.rotateLeft]
  split
  · rfl
  · rw [sumAppend, Nat.add_comm, ← sumAppend, List.take_append_drop]

private theorem lengthRotate (a : List Nat) (g : Nat) :
    (a.rotateLeft g).length = a.length := by
  simp only [List.rotateLeft]
  split
  · rfl
  · have h := congrArg List.length (List.take_append_drop (g % a.length) a)
    simpa only [List.length_append, Nat.add_comm] using h

private theorem convolution_length (gaps a : List Nat) :
    (convolution gaps a).length = a.length := by
  induction gaps with
  | nil => rfl
  | cons g gs ih =>
    simp [convolution, difference, List.length_zipWith, lengthRotate, ih]

private theorem sumZip (a b : List Nat) (h : a.length = b.length) :
    (List.zipWith (· + ·) a b).sum = a.sum + b.sum := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, List.sum_cons, ih ys h]
      omega

theorem difference_mass (a : List Nat) (g : Nat) :
    (difference g a).sum = 2 * a.sum := by
  rw [difference, sumZip a _ (lengthRotate a g).symm, sumRotate]
  omega

theorem convolution_mass (a : List Nat) (gaps : List Nat) :
    (convolution gaps a).sum = 2 ^ gaps.length * a.sum := by
  induction gaps with
  | nil => simp [convolution]
  | cons g gs ih =>
    rw [convolution, difference_mass, ih, List.length_cons, Nat.pow_succ]
    ac_rfl

private theorem parityMass (a : List Nat) :
    (parityMask a).sum % 2 = a.sum % 2 := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change (x % 2 + (parityMask xs).sum) % 2 = (x + xs.sum) % 2
    omega

private theorem parityMassLe (a : List Nat) :
    (parityMask a).sum ≤ a.sum := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change x % 2 + (parityMask xs).sum ≤ x + xs.sum
    exact Nat.add_le_add (Nat.mod_le _ _) ih

/-- The unit condition is evaluated on the actual cyclic convolutions of the
input bits. This theorem has no case limit on the lane count or gap list. -/
theorem sparse_inverse_bound (remaining first : Nat) (rest : List Nat)
    (mask : List Bool) (_width : mask.length = remaining + 1)
    (inverse : quotientUnit remaining
        (convolution (first :: rest) (mask.map Bool.toNat))) :
    remaining ≤ 2 ^ (first :: rest).length * taps mask := by
  let a := convolution (first :: rest) (mask.map Bool.toNat)
  have hMass : a.sum = 2 ^ (first :: rest).length * taps mask :=
    convolution_mass _ _
  have hEven : a.sum % 2 = 0 := by
    change (difference first (convolution rest (mask.map Bool.toNat))).sum % 2 = 0
    rw [difference_mass]
    omega
  change quotientUnit remaining a at inverse
  rcases inverse with unit | complement
  · have hParity := parityMass a
    rw [unit] at hParity
    simp [hEven] at hParity
  · have hWeight := parityMassLe a
    rw [complement] at hWeight
    rw [← hMass]
    simpa using hWeight

/-- The output at lane zero on input e₀+eⱼ is
(a₀+aⱼ) mod 2 (using reflected input indices). The correct value is one
for each j≠0. The membership quantifier covers every remaining lane. -/
def passesPairPulses : List Nat → Prop
  | [] => True
  | x :: xs => ∀ y ∈ xs, (x + y) % 2 = 1

theorem pair_pulses_determine_quotient (remaining : Nat) (a : List Nat)
    (width : a.length = remaining + 1) (tests : passesPairPulses a) :
    quotientUnit remaining a := by
  cases a with
  | nil => simp at width
  | cons x xs =>
    have len : xs.length = remaining := by simpa using width
    change ∀ y ∈ xs, (x + y) % 2 = 1 at tests
    have others : ∀ y ∈ xs, y % 2 = 1 - x % 2 := by
      intro y hy
      have h := tests y hy
      omega
    have tail : parityMask xs = List.replicate remaining (1 - x % 2) := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simpa [parityMask] using len, List.forall_mem_map.mpr others⟩
    change (x % 2 :: parityMask xs = 1 :: List.replicate remaining 0) ∨
      (x % 2 :: parityMask xs = 0 :: List.replicate remaining 1)
    have bit : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases bit with h | h <;> simp [tail, h]

/-- Every inverse that passes the physical even-pulse tests satisfies the
support lower bound for arbitrary positive lane width and any nonempty
list of cyclic binomial factors. -/
theorem physical_sparse_bound (remaining first : Nat) (rest : List Nat)
    (mask : List Bool) (width : mask.length = remaining + 1)
    (tests : passesPairPulses (convolution (first :: rest) (mask.map Bool.toNat))) :
    remaining ≤ 2 ^ (first :: rest).length * taps mask := by
  apply sparse_inverse_bound remaining first rest mask width
  apply pair_pulses_determine_quotient _ _ _ tests
  simpa [convolution_length] using width

#print axioms difference_mass
#print axioms convolution_mass
#print axioms sparse_inverse_bound
#print axioms pair_pulses_determine_quotient
#print axioms physical_sparse_bound
end SparseBound
