import CoverCorrection

/-!
# A normalized lift of Frobenius on the Legendre double cover

The numerator is X^p + A. The denominator D has degree less than p,
so infinity maps to infinity. The ordinate is yT/D². No critical
point condition is imposed on the map upstairs.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

variable {S : Type} [CommRing S] {e : R} {u : K} {σ : R →+* K}
  {ρ : S →+* K} {τ : R →+* S}

/-- A solution of the polynomial identity with marked roots 0, 1, z.
The degree of T gives the homogenization bound at the fourth section ∞. -/
@[ext]
structure CoverLift (σ : R →+* K) (p s : ℕ) (u : K) where
  A : R[X]
  D : R[X]
  T : R[X]
  z : R
  num : A.natDegree < p
  den : D.natDegree < p
  ord : T.natDegree ≤ 2*p-2
  lower : A.map σ = 0
  denominator : D.map σ = 1
  ordinate : T.map σ = (L u)^s
  section_eq : σ z = u
  equation : coverEquation (X^p+A) D T z = 0

namespace CoverLift

/-- Reduction commutes with the polynomial identity and respects all bounds. -/
def reduce (x : CoverLift σ p s u) (τ : R →+* S) (ρ : S →+* K) (agree : ρ.comp τ = σ) :
    CoverLift ρ p s u where
  A := x.A.map τ
  D := x.D.map τ
  T := x.T.map τ
  z := τ x.z
  num := natDegree_map_le.trans_lt x.num
  den := natDegree_map_le.trans_lt x.den
  ord := natDegree_map_le.trans x.ord
  lower := by rw [map_map,agree,x.lower]
  denominator := by rw [map_map,agree,x.denominator]
  ordinate := by rw [map_map,agree,x.ordinate]
  section_eq := by rw [← RingHom.comp_apply,agree,x.section_eq]
  equation := by
    simpa only [equation_map,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_zero] using congrArg (Polynomial.map τ) x.equation

variable [Fact p.Prime] [CharP K p]

/-- The initial lift in characteristic p. -/
def initial (eq : p = 2*s+1) (fixed : u^p = u) :
    CoverLift (RingHom.id K) p s u where
  A := 0
  D := 1
  T := (L u)^s
  z := u
  num := by rw [natDegree_zero]; omega
  den := by rw [natDegree_one]; omega
  ord := by compute_degree!; omega
  lower := Polynomial.map_id
  denominator := Polynomial.map_id
  ordinate := Polynomial.map_id
  section_eq := rfl
  equation := by rw [add_zero]; exact residue_equation eq fixed

end CoverLift
end ArithmeticLine.Legendre
