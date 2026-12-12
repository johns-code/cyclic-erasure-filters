import Std

/-! Kernel-reduced finite certificates. The candidate inverse is built by
multiplying the usual alternating inverses of the factors separately. The
divisor rule is used only as a prediction, after the mask has been computed.
-/
namespace PrimeChecks

private def rotate (n g mask : Nat) : Nat :=
  let r := g % n
  ((mask <<< r) ||| (mask >>> (n-r))) &&& ((1 <<< n)-1)

private def difference (n g mask : Nat) := mask ^^^ rotate n g mask

private def alternating (n a : Nat) : Nat :=
  (List.range (n/2)).foldl (fun mask i => mask ||| (1 <<< (((2*i+1)*a) % n))) 0

private def inverse (n b : Nat) : Nat :=
  let first := alternating n 1
  (List.range (n/2)).foldl (fun mask j => mask ^^^ rotate n ((2*j+1)*b) first) 0

private def weight (n mask : Nat) : Nat :=
  let w := ((List.range n).filter (fun i => mask.testBit i)).length
  min w (n-w)

private def minWeight (n b : Nat) : Nat := weight n (inverse n b)

private def divisorTest (p : Nat) : Bool :=
  let k := (p+1)/4
  (List.range (p-1)).all fun i =>
    let b := i+1
    let mask := inverse p b
    let image := difference p b (difference p 1 mask)
    let imageComplement := difference p b (difference p 1 (mask ^^^ ((1 <<< p)-1)))
    let t := b*((p+1)/2) % p
    let q := min t (p-t)
    image == (1 <<< p)-2 && imageComplement == image &&
      k ≤ weight p mask && ((weight p mask == k) == (k % q == 0))

private def inverseResidue (p a : Nat) : Nat :=
  ((List.range p).find? (fun u => a*u % p == 1)).getD 0

/-- For each t in 2,...,p-1, take the normalized triple 0,1,t. Measure the
three individual inverse weights at gaps with ratios t,1-t,t/(t-1).
Each (unordered) triple has six orderings and there are p(p-1) affine maps. -/
private def tripleCounts (p : Nat) : List Nat :=
  let k := (p+1)/4
  let weights := (List.range p).map (minWeight p)
  let score := fun t =>
    let ratios := [t, p+1-t, (t*inverseResidue p (t-1)) % p]
    (ratios.filter (fun u => weights[u]! == k)).length
  let scores := (List.range (p-2)).map (fun i => score (i+2))
  (List.range 4).map fun j => scores.count j * p * (p-1) / 6

set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- This checks the normalized target's inverse and its complementary
physical mask as well as its minimum weight and the divisor prediction. -/
theorem normalized_mask_checks :
    [5,7,11,13,17,19,23,29,31,37].all divisorTest = true := by decide

/-- Four entries count triples with zero through three sharp targets. -/
theorem incidence_checks :
    [5,7,11,13,17,19,23,29,31,37].map tripleCounts =
      [[0,0,10,0], [0,0,21,14], [0,110,55,0], [52,156,78,0],
       [0,544,136,0], [456,342,171,0], [0,1518,253,0], [2436,812,406,0],
       [1240,2790,465,0], [4440,2664,666,0]] := by decide

#print axioms normalized_mask_checks
#print axioms incidence_checks
end PrimeChecks
