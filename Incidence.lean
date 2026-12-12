import Std

/-! The signed-divisor incidence step for sharp three-erasure targets.
For n = 4k ± 1 and k ≥ 3, two signed doubles of divisors of k can
sum to 1 modulo n only when they are the identical midpoint residue.
The classification connecting optimal filters to these divisors is
proved separately in the manuscript.
-/
namespace SharpIncidence

theorem divisor_gap (k d : Nat) (hk : 0 < k) (hd : d ∣ k) :
    d = k ∨ 2 * d ≤ k := by
  obtain ⟨q, hq⟩ := hd
  cases q with
  | zero => simp at hq; omega
  | succ q =>
    cases q with
    | zero => simp at hq; omega
    | succ q =>
      right
      have h := Nat.mul_le_mul_left d (show 2 ≤ q + 2 by omega)
      simpa [Nat.mul_comm] using hq ▸ h

/-- An integral lift of a sharp normalized residue. -/
def signedDivisor (k : Nat) (x : Int) : Prop :=
  ∃ d : Nat, 0 < d ∧ d ∣ k ∧ (x = 2 * (d : Int) ∨ x = -(2 * (d : Int)))

private theorem signed_gap (k : Nat) (hk : 0 < k) (x : Int) (hx : signedDivisor k x) :
    x = 2 * (k : Int) ∨ x = -(2 * (k : Int)) ∨
      -(k : Int) ≤ x ∧ x ≤ (k : Int) := by
  obtain ⟨d, _, divides, sign⟩ := hx
  have hd := divisor_gap k d hk divides
  omega

private theorem signed_even (k : Nat) (x : Int) (hx : signedDivisor k x) :
    x % 2 = 0 := by
  obtain ⟨d, _, _, sign⟩ := hx
  omega

/-- The modular conclusion also fixes the signs of the two equal lifts. -/
theorem signed_divisor_incidence (k : Nat) (hk : 3 ≤ k) (n x y : Int)
    (width : n = 4 * (k : Int) + 1 ∨ n = 4 * (k : Int) - 1)
    (hx : signedDivisor k x) (hy : signedDivisor k y) (congruent : (x+y) % n = 1) :
    (n = 4 * (k : Int) + 1 ∧ x = -(2 * (k : Int)) ∧ y = x) ∨
    (n = 4 * (k : Int) - 1 ∧ x = 2 * (k : Int) ∧ y = x) := by
  have hpos : 0 ≤ n := by omega
  have xcases := signed_gap k (by omega) x hx
  have ycases := signed_gap k (by omega) y hy
  have xe := signed_even k x hx
  have ye := signed_even k y hy
  let q := (x + y) / n
  have hq : 1 + n * q = x + y := by
    simpa [q, congruent] using Int.emod_add_ediv (x+y) n
  have lower : -2 < q := by
    apply Classical.byContradiction
    intro bad
    have hm := Int.mul_le_mul_of_nonneg_left (show q ≤ -2 by omega) hpos
    omega
  have upper : q < 2 := by
    apply Classical.byContradiction
    intro bad
    have hm := Int.mul_le_mul_of_nonneg_left (show 2 ≤ q by omega) hpos
    omega
  have three : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  rcases three with h | h | h <;> simp [h] at hq <;> omega

theorem common_midpoint (k : Nat) (hk : 3 ≤ k) (n x y : Int)
    (width : n = 4 * (k : Int) + 1 ∨ n = 4 * (k : Int) - 1)
    (hx : signedDivisor k x) (hy : signedDivisor k y) (congruent : (x+y) % n = 1) :
    x = y ∧ (2 * x) % n = 1 := by
  have h := signed_divisor_incidence k hk n x y width hx hy congruent
  have eq : x = y := by omega
  have twice : 2 * x = x + y := by omega
  exact ⟨eq, by simpa [twice] using congruent⟩

#print axioms divisor_gap
#print axioms signed_divisor_incidence
#print axioms common_midpoint
end SharpIncidence
