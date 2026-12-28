import CoverDifferential

/-!
# The finite branch sections

A simple root of the cubic is fixed by the lifted map.
At that root the line derivative equals the square of
the scalar on the invariant differential.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

namespace CoverLift

variable [Fact p.Prime] {a : ZMod p} {m : ℕ} {σ : ZMod (p^m) →+* ZMod p}

local notation "B" => ZMod (p^m)

/-- In the finite chart D has value one in the residue field. -/
theorem denominator_at (x : CoverLift σ p s a) (r : B) :
    σ (x.D.eval r) = 1 := by
  rw [← eval₂_at_apply,← eval_map,x.denominator,eval_one]

theorem numerator_at (x : CoverLift σ p s a) (r : B) :
    σ ((X^p+x.A).eval r) = σ r := by
  rw [← eval₂_at_apply,← eval_map,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
    x.lower,add_zero,eval_pow,eval_X,ZMod.pow_card]

private theorem simple_fixed (pos : 0 < m) (x : CoverLift σ p s a)
    (r : B) (root : (L x.z).eval r = 0) (unit : IsUnit ((derivative (L x.z)).eval r)) :
    (X^p+x.A).eval r = r*x.D.eval r := by
  let t := (X^p+x.A).eval r
  let d := x.D.eval r
  have ud := prime_power_unit pos σ _ (show σ d ≠ 0 by rw [x.denominator_at]; exact one_ne_zero)
  have at_r := congrArg (eval r) x.equation
  rw [coverEquation,eval_sub,eval_zero,sub_eq_zero] at at_r
  conv_rhs at at_r => rw [eval_mul,root,zero_mul]
  simp only [eval_mul,eval_sub,eval_C] at at_r
  have zero : t*(t-d)*(t-x.z*d) = 0 := by
    apply ud.mul_left_cancel
    rw [mul_zero,← mul_assoc,← mul_assoc]
    exact at_r
  let J := t^2+t*r*d+r^2*d^2-(1+x.z)*(t*d+r*d^2)+x.z*d^2
  have u : IsUnit J := by
    apply prime_power_unit pos σ
    have diff : σ J = σ ((derivative (L x.z)).eval r) := by
      have ht : σ t = σ r := x.numerator_at r
      have hd : σ d = 1 := x.denominator_at r
      simp only [J,map_add,map_sub,map_mul,map_pow,map_one,hd,ht,
        derivative_mul,derivative_X,derivative_one,derivative_C,
        eval_mul,eval_add,eval_sub,eval_C,eval_X,eval_one,eval_zero,map_zero]
      ring
    rw [diff]
    exact (unit.map σ).ne_zero
  apply sub_eq_zero.mp
  change t-r*d = 0
  apply u.mul_right_cancel
  rw [zero_mul]
  simp only [eval_mul,eval_sub,eval_X,eval_one,eval_C] at root
  unfold J
  linear_combination zero - d^3*root

/-- This polynomial equation gives the pullback at a branch section
even if the scalar is a zero divisor. -/
theorem partial_identity (pos : 0 < m) (x : CoverLift σ p s a)
    {c : B} (h : Polynomial.wronskian x.D (X^p+x.A) = C c*x.T) :
    partialN (X^p+x.A) x.D x.z*C c =
      x.D*(derivative (L x.z)*x.T+2*L x.z*derivative x.T)-4*derivative x.D*L x.z*x.T := by
  have first := (derivative_identities x.equation).1
  rw [h,← mul_assoc,mul_comm _ x.T] at first
  exact x.ordinate_cancel pos first

theorem branch_slope (pos : 0 < m) (x : CoverLift σ p s a)
    {c : B} (h : Polynomial.wronskian x.D (X^p+x.A) = C c*x.T)
    (r : B) (root : (L x.z).eval r = 0) (unit : IsUnit ((derivative (L x.z)).eval r)) :
    let N := X^p+x.A
    N.eval r = r*x.D.eval r ∧ x.T.eval r = c*(x.D.eval r)^2 ∧
      (derivative N).eval r-r*(derivative x.D).eval r = c^2*x.D.eval r := by
  intro N
  have fixed := x.simple_fixed pos r root unit
  have ud := prime_power_unit pos σ _ (show σ (x.D.eval r) ≠ 0 by
    rw [x.denominator_at]; exact one_ne_zero)
  have part : (partialN N x.D x.z).eval r =
      (x.D.eval r)^3*(derivative (L x.z)).eval r := by
    simp only [partialN,N,eval_mul,eval_add,eval_sub,eval_ofNat,eval_C,
      derivative_mul,derivative_sub,derivative_X,derivative_C,derivative_one,
      eval_X,eval_zero,eval_one,eval_pow]
    simp only [eval_add,eval_pow,eval_X] at fixed
    rw [fixed]
    ring
  have value : x.T.eval r = c*(x.D.eval r)^2 := by
    have eq := congrArg (eval r) (x.partial_identity pos h)
    rw [eval_mul,part,eval_C,eval_sub,eval_mul,eval_add,eval_mul,
      eval_mul,eval_mul,root,eval_mul,eval_mul,root] at eq
    apply (ud.mul unit).mul_left_cancel
    linear_combination -eq
  refine ⟨fixed,value,?_⟩
  have d := congrArg (eval r) h
  rw [quotient_numerator,eval_sub,eval_mul,eval_mul,fixed,eval_mul,eval_C,value] at d
  apply ud.mul_right_cancel
  unfold N
  linear_combination d

end CoverLift
end ArithmeticLine.Legendre
