import CoverTensor

/-!
# From a polynomial identity to a formal map

The two factors of the ordinate separate the branch points
above zero and infinity. A first derivative gives the scalar
on the invariant differential.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Gaussian

open Legendre Legendre.CoverLift Branch
variable {R : Type} [CommRing R] {b : R} {U V W : R[X]}

theorem lift_identity (h : X^2*U^4-V^4 = (X^2-1)*W^2) :
    coverEquation (X*U^2) (V^2) (U*V*W) (-1) = 0 := by
  rw [coverEquation,map_neg,map_one]
  linear_combination X*U^2*V^2*h

theorem lift_derivative (h : U*V+2*X*(derivative U*V-U*derivative V) = C b*W) :
    Polynomial.wronskian (V^2) (X*U^2) = C b*(U*V*W) := by
  rw [CoverLift.quotient_numerator,derivative_mul,derivative_X,derivative_pow,derivative_pow]
  norm_num [map_ofNat]
  linear_combination U*V*h

theorem on_branch (zero : U.eval 0 = b) (one : V.eval 0 = 1)
    (eq : X^2*U^4-V^4 = (X^2-1)*W^2)
    (d : U*V+2*X*(derivative U*V-U*derivative V) = C b*W) :
    ∃ F : PowerSeries R, (V : PowerSeries R)^2*F = PowerSeries.X*(U : PowerSeries R)^2 ∧
      preserves (legendre (-1)) 1 (b^2) F := by
  have unit : IsUnit ((V^2).eval 0) := by simp [one]
  have at_zero : (X*U^2).eval 0 = 0 := by simp
  have slope : (derivative (X*U^2)).eval 0 = b^2 * (V^2).eval 0 := by
    rw [derivative_mul,derivative_X,eval_add,eval_mul,eval_one,eval_pow,zero,eval_mul,
      eval_X,zero_mul,add_zero,one_mul,eval_pow,one,one_pow,mul_one]
  obtain ⟨F,h,ok⟩ := series_of_cover unit at_zero slope (lift_derivative d) (lift_identity eq)
  rw [Polynomial.coe_pow,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_pow] at h
  exact ⟨F,h,ok⟩

end ArithmeticLine.Gaussian
