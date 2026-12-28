import BranchCommutation
import CoverWronskian

/-!
# The quadratic tensor on the base of a Legendre cover

The invariant differential on the cover squares to (dX)²/L(X).
This proof interprets a rational map as a series at zero by
inverting its denominator in the formal power series ring.
-/
noncomputable section
open PowerSeries

namespace ArithmeticLine.Branch

variable {R : Type} [CommRing R] {n k : ℕ} {a b : R} {F G U H : R⟦X⟧}


open Legendre.CoverLift

/-- The unit in the denominator of the quadratic differential. -/
def legendre (z : R) : R⟦X⟧ := (X-1)*(X-C z)

theorem legendre_at_zero (z : R) : constantCoeff (legendre z) = z := by
  simp [legendre]

private theorem legendre_subst (z : R) (zero : constantCoeff F = 0) :
    subst F (legendre z) = (F-1)*(F-C z) := by
  have h := HasSubst.of_constantCoeff_zero' zero
  have one : subst F (1:R⟦X⟧) = 1 := by rw [← coe_substAlgHom h,map_one]
  rw [legendre,subst_mul h,subst_sub h,subst_sub h,subst_X h,one,subst_C]
  rfl

private theorem tensor_equation {N D T : R⟦X⟧} {z c : R}
    (unit : IsUnit D) (prod : D*F = N)
    (w : derivative N*D-N*derivative D = C c*T)
    (eq : D*N*(N-D)*(N-C z*D) = X*(X-1)*(X-C z)*T^2) :
    X*legendre z*(derivative F)^2 = C (c^2)*F*((F-1)*(F-C z)) := by
  have d : D^2*derivative F = C c*T := by
    rw [← prod,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at w
    linear_combination w
  rw [← prod] at eq
  apply (unit.pow 4).mul_left_cancel
  rw [legendre,map_pow]
  have square := congrArg (fun P : R⟦X⟧ => P^2) d
  linear_combination X*(X-1)*(X-C z)*square - (C c)^2*eq

/-- A normalized cover equation and its differential determine
a formal map with the required multiplier on the base. -/
theorem series_of_cover {N D T : Polynomial R} {z c : R}
    (unit : IsUnit (D.eval 0)) (zero : N.eval 0 = 0)
    (slope : (Polynomial.derivative N).eval 0 = c^2*D.eval 0)
    (w : Polynomial.wronskian D N = Polynomial.C c*T)
    (eq : Legendre.coverEquation N D T z = 0) :
    ∃ F : R⟦X⟧, (D:R⟦X⟧)*F = (N:R⟦X⟧) ∧ preserves (legendre z) 1 (c^2) F := by
  have ud : IsUnit (D:R⟦X⟧) := by
    rw [isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero]
    exact unit
  obtain ⟨B,h⟩ := ud.exists_right_inv
  let F := B*(N:R⟦X⟧)
  have prod : (D:R⟦X⟧)*F = (N:R⟦X⟧) := by rw [show F = _ from rfl,← mul_assoc,h,one_mul]
  have zf : constantCoeff F = 0 := by
    rw [show F = _ from rfl,map_mul,Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero,
      zero,mul_zero]
  refine ⟨F,prod,zf,?_,?_⟩
  · have dd := congrArg (fun f : R⟦X⟧ => constantCoeff (derivative f)) prod
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,zf,derivative_coe,
      Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero,slope,zero_mul,add_zero] at dd
    apply unit.mul_left_cancel
    exact dd.trans (mul_comm _ _)
  have k := congrArg (fun P : Polynomial R => (P:R⟦X⟧)) w
  simp only [quotient_numerator,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_C,← derivative_coe] at k
  unfold Legendre.coverEquation at eq
  have e := congrArg (fun P : Polynomial R => (P:R⟦X⟧)) (sub_eq_zero.mp eq)
  simp only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_C,Polynomial.coe_X,
    Polynomial.coe_one,Polynomial.coe_pow] at e
  rw [pow_one,pow_one,legendre_subst z zf]
  exact tensor_equation ud prod k e

end ArithmeticLine.Branch
