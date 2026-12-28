import Mathlib

/-!
# The polynomial equation for a lift of the double cover

Write x ↦ N/D and y ↦ yT/D². After multiplication by D⁴
the equation is DN(N−D)(N−zD) = X(X−1)(X−z)T².
Both the rational map and its marked section may vary.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

/-- The difference of the two sides of the affine equation. -/
def coverEquation (N D T : R[X]) (z : R) : R[X] :=
  D*N*(N-D)*(N-C z*D) - L z*T^2

/-- The derivative in the directions A, B, J and v of N, D, T and z. -/
def coverDerivative (N D T : R[X]) (z : R) (A B J : R[X]) (v : R) : R[X] :=
  (B*N+D*A)*(N-D)*(N-C z*D) + D*N*(A-B)*(N-C z*D) +
  D*N*(N-D)*(A-C v*D-C z*B) + C v*X*(X-1)*T^2 - 2*L z*T*J

variable {S : Type} [CommRing S]

theorem equation_map (σ : R →+* S) (N D T : R[X]) (z : R) :
    (coverEquation N D T z).map σ = coverEquation (N.map σ) (D.map σ) (T.map σ) (σ z) := by
  simp [coverEquation]

theorem variation_map (σ : R →+* S) (N D T : R[X]) (z : R) (A B J : R[X]) (v : R) :
    (coverDerivative N D T z A B J v).map σ =
      coverDerivative (N.map σ) (D.map σ) (T.map σ) (σ z) (A.map σ) (B.map σ) (J.map σ) (σ v) := by
  simp only [coverDerivative,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_ofNat,Polynomial.map_one]

private theorem linear_product {e : R[X]} (sq : e^2 = 0) (f g a b : R[X]) :
    (f+e*a)*(g+e*b) = f*g + e*(a*g+f*b) := by
  linear_combination a*b*sq

/-- Exact Taylor formula across an ideal of square zero. -/
theorem equation_step {e : R} (sq : e^2 = 0) (N D T : R[X]) (z : R)
    (A B J : R[X]) (v : R) :
    coverEquation (N+C e*A) (D+C e*B) (T+C e*J) (z+e*v) =
      coverEquation N D T z + C e*coverDerivative N D T z A B J v := by
  have h : (C e)^2 = 0 := by rw [← map_pow,sq,map_zero]
  have product := linear_product h
  have diff (f g a b : R[X]) : (f+C e*a)-(g+C e*b) = (f-g)+C e*(a-b) := by ring
  have tail : L (z+e*v) = L z + C e * (-(X*(X-1)*C v)) := by
    rw [map_add,map_mul]
    ring
  unfold coverEquation
  rw [tail,map_add,map_mul,product,product (C z) D,diff,diff,product,product,
    pow_two (T+C e*J),product T T,product]
  unfold coverDerivative
  ring

/-- There are at most 4p scalar equations after the leading coefficient
of the numerator and the pole at infinity have been fixed. -/
theorem equation_degree {N D T : R[X]} (z : R) (hp : 0 < p)
    (a : N.natDegree ≤ p) (b : D.natDegree < p) (c : T.natDegree ≤ 2*p-2) :
    (coverEquation N D T z).natDegree < 4*p := by
  unfold coverEquation
  compute_degree!
  omega

end ArithmeticLine.Legendre
