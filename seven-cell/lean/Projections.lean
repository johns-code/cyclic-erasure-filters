import Std

/-!
# Ordinary similarity and Frobenius descent over the four-element field

The code 0, 1, 2, 3 represents 0, 1, α, 1+α, with α²=1+α.
For T=(I+zP)σ, σ squares the coefficients and fixes z. The two nonconstant
coefficients of T² are `linearTerm P` and `quadraticTerm P`. A 2×2
idempotent over a field has rank one precisely when it is neither 0 nor I.
All finite certificates below use Lean kernel reduction.
-/

namespace SevenCellProjections

set_option maxRecDepth 60000
set_option maxHeartbeats 0

abbrev F := Fin 4

def addF (x y : F) : F := ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩

def timesAlpha (y : F) : F :=
  match y.val with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 1

def mulF (x y : F) : F :=
  match x.val with
  | 0 => 0
  | 1 => y
  | 2 => timesAlpha y
  | _ => addF y (timesAlpha y)

def sq (x : F) : F := mulF x x

/-- Check that the small arithmetic tables implement the field used in the paper. -/
theorem field_laws :
    (∀ x y : F, addF x y = addF y x ∧ mulF x y = mulF y x) ∧
    (∀ x y z : F, addF (addF x y) z = addF x (addF y z) ∧
      mulF (mulF x y) z = mulF x (mulF y z) ∧
      mulF x (addF y z) = addF (mulF x y) (mulF x z)) ∧
    (∀ x : F, addF x 0 = x ∧ addF x x = 0 ∧ mulF x 1 = x ∧
      (x ≠ 0 → mulF x (sq x) = 1) ∧ sq (sq x) = x) ∧
    sq 2 = addF 1 2 := by decide

structure Mat where
  a : F
  b : F
  c : F
  d : F
  deriving DecidableEq, Repr

def zero : Mat := ⟨0,0,0,0⟩
def ident : Mat := ⟨1,0,0,1⟩
def diag : Mat := ⟨1,0,0,0⟩
def B : Mat := ⟨2,1,1,3⟩

def add (x y : Mat) : Mat :=
  ⟨addF x.a y.a, addF x.b y.b, addF x.c y.c, addF x.d y.d⟩

def dot (a b c d : F) : F := addF (mulF a c) (mulF b d)

def mul (x y : Mat) : Mat :=
  ⟨dot x.a x.b y.a y.c, dot x.a x.b y.b y.d,
   dot x.c x.d y.a y.c, dot x.c x.d y.b y.d⟩

def det (x : Mat) : F := addF (mulF x.a x.d) (mulF x.b x.c)
def frob (x : Mat) : Mat := ⟨sq x.a, sq x.b, sq x.c, sq x.d⟩

/-- Columns (1,α) and (1,α²) span the kernel and image respectively. -/
def P : Mat := ⟨1,1,2,3⟩
def J : Mat := ⟨0,1,1,0⟩

/-- In this eigenbasis, squaring the frame exchanges its two columns. -/
theorem companion_basis : det P = 1 ∧ frob P = mul P J ∧
    mul B P = mul P ⟨0,0,0,1⟩ := by decide

def isRankOneProjector (p : Mat) : Bool := decide (mul p p = p ∧ p ≠ zero ∧ p ≠ ident)

def allMatrices : List Mat :=
  (List.finRange 4).flatMap fun a => (List.finRange 4).flatMap fun b =>
  (List.finRange 4).flatMap fun c => (List.finRange 4).map fun d => ⟨a,b,c,d⟩

def projectors := allMatrices.filter isRankOneProjector

theorem enumeration_complete (p : Mat) : p ∈ allMatrices := by
  obtain ⟨a,b,c,d⟩ := p
  have covers : ∀ x : F, x ∈ List.finRange 4 := by decide
  simp only [allMatrices, List.mem_flatMap, List.mem_map]
  exact ⟨a, covers a, b, covers b, c, covers c, d, covers d, rfl⟩

theorem projector_census : allMatrices.length = 256 ∧ projectors.length = 20 ∧
    projectors.Nodup := by decide

/-- The first nonzero column supplies an eigenvector for a nonzero projector. -/
def firstNonzeroColumn (p : Mat) : F × F :=
  if p.a ≠ 0 ∨ p.c ≠ 0 then (p.a,p.c) else (p.b,p.d)

def eigenbasis (p : Mat) : Mat :=
  let (u,v) := firstNonzeroColumn p
  let (w,x) := firstNonzeroColumn (add ident p)
  ⟨u,w,v,x⟩

/-- Each projector is ordinarily similar to diag(1,0), via a supplied eigenbasis. -/
theorem ordinary_similarity (p : Mat) (hp : isRankOneProjector p = true) :
    det (eigenbasis p) ≠ 0 ∧ mul p (eigenbasis p) = mul (eigenbasis p) diag := by
  obtain ⟨a,b,c,d⟩ := p
  exact (by decide : ∀ a b c d : F, let p : Mat := ⟨a,b,c,d⟩
    isRankOneProjector p = true →
    det (eigenbasis p) ≠ 0 ∧ mul p (eigenbasis p) = mul (eigenbasis p) diag) a b c d hp

/-- Coefficients of z and z² in det(I+zP) by the 2×2 determinant formula. -/
def detCoefficients (p : Mat) : F × F := (addF p.a p.d, det p)

theorem determinant_coefficients (p : Mat) (hp : isRankOneProjector p = true) :
    detCoefficients p = (1,0) := by
  obtain ⟨a,b,c,d⟩ := p
  exact (by decide : ∀ a b c d : F, let p : Mat := ⟨a,b,c,d⟩
    isRankOneProjector p = true → detCoefficients p = (1,0)) a b c d hp

def linearTerm (p : Mat) : Mat := add p (frob p)
def quadraticTerm (p : Mat) : Mat := mul p (frob p)
def complementary (p : Mat) : Bool := decide (frob p = add ident p)
def collapse (p : Mat) : Bool := decide (linearTerm p = ident ∧ quadraticTerm p = zero)
def isScalar (p : Mat) : Bool := decide (p.b = 0 ∧ p.c = 0 ∧ p.a = p.d)
def scalarSquare (p : Mat) : Bool := isScalar (linearTerm p) && isScalar (quadraticTerm p)

/-- Exactly B and its conjugate have scalar square, necessarily (1+z)I. -/
theorem scalar_square_classification (p : Mat) (hp : isRankOneProjector p = true) :
    scalarSquare p = collapse p ∧ collapse p = complementary p ∧
    (complementary p = true ↔ p = B ∨ p = frob B) := by
  obtain ⟨a,b,c,d⟩ := p
  exact (by decide : ∀ a b c d : F, let p : Mat := ⟨a,b,c,d⟩
    isRankOneProjector p = true → scalarSquare p = collapse p ∧
    collapse p = complementary p ∧ (complementary p = true ↔ p = B ∨ p = frob B)) a b c d hp

theorem complementary_census : projectors.filter complementary = [B, frob B] ∧ B ≠ frob B ∧
    (projectors.filter (fun p => !(scalarSquare p))).length = 18 := by decide

#print axioms field_laws
#print axioms companion_basis
#print axioms enumeration_complete
#print axioms projector_census
#print axioms ordinary_similarity
#print axioms determinant_coefficients
#print axioms scalar_square_classification
#print axioms complementary_census

end SevenCellProjections
