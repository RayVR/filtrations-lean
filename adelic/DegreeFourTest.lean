import CoverTensor

/-!
# A degree four test on the Legendre line

The map 4zX(X−1)(X−z)/(X²−z)² is the reciprocal of the
duplication formula times z. It fixes zero with derivative four.
Its tensor on the base is the same one as for the ordinary lift.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Branch

variable {R : Type} [CommRing R]
local notation "L" z:max => (X*(X-(1:Polynomial _))*(X-C z))

theorem degree_four {z : R} (unit : IsUnit z) :
    ∃ G : PowerSeries R,
      ((PowerSeries.X)^2-PowerSeries.C z)^2 * G =
        4*PowerSeries.C z*PowerSeries.X*(PowerSeries.X-1)*(PowerSeries.X-PowerSeries.C z) ∧
      preserves (legendre z) 1 4 G := by
  let P := X^2-C z
  let M := X^2-2*C z*X+C z
  let J := X^2-2*X+C z
  let N := 4*C z*L z
  let T := -2*C z*P*M*J
  have cover : Legendre.coverEquation N (P^2) T z = 0 := by
    have first : N-P^2 = -M^2 := by unfold N M P; ring
    have second : N-C z*P^2 = -C z*J^2 := by unfold N J P; ring
    rw [Legendre.coverEquation,first,second]
    unfold N T
    ring
  have w : Polynomial.wronskian (P^2) N = C (2:R)*T := by
    have d : derivative N = 4*C z*(3*X^2-2*(1+C z)*X+C z) := by
      unfold N
      simp [derivative_mul]
      ring
    have diff : derivative (P^2) = 4*X*P := by
      rw [derivative_pow]
      simp [P,map_ofNat]
      ring
    rw [Legendre.CoverLift.quotient_numerator,d,diff,map_ofNat]
    unfold N T P J M
    ring
  have ud : IsUnit ((P^2).eval 0) := by simpa [P] using unit.pow 2
  have zero : N.eval 0 = 0 := by simp [N]
  have slope : (derivative N).eval 0 = (2:R)^2*(P^2).eval 0 := by
    simp [N,P,derivative_mul]
    ring
  obtain ⟨G,prod,h⟩ := series_of_cover ud zero slope w cover
  refine ⟨G,?_,by convert h using 1; norm_num⟩
  have four : ((4:R[X]) : PowerSeries R) = 4 := by
    rw [← map_ofNat C 4,Polynomial.coe_C,map_ofNat]
  simpa only [P,N,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_C,
    Polynomial.coe_X,Polynomial.coe_one,four,mul_assoc] using prod

end ArithmeticLine.Branch
