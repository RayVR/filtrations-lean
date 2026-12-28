import QuadrantSlices

/-!
# Recover the double transform by a shear

Scale the two axes separately. The exponential weight depends
only on the sum of the two new coordinates. Integrate first
on the lines where this sum is constant.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal
namespace HeightGeometry.Quadrant

variable {f g : ℝ → ℝ} {a b : ℝ}
local notation "E(" a "," x ")" => (Real.exp (-(a*x)))
local notation "half" => (volume.restrict (Ioi (0:ℝ)))

local notation "W(" a ")" => (Set.indicator (Ioi (0:ℝ)) (fun x => E(a,x)))

variable {F G : ℝ → ℝ → ℝ} {C D : ℝ}
local notation "T(" F "," b ")" => (fun x => laplace (F x) b)

local notation "k(" F "," a "," b "," x "," y ")" =>
  (exp (-x) * (exp (-y) * F (x/a) (y/b)))
local notation "whole(" F "," a "," b ")" =>
  (∫ x : ℝ, ∫ y : ℝ, k(F,a,b,x,y))
local notation "slice(" F "," a "," b "," r ")" =>
  (∫ x : ℝ, F (x/a) ((-x+r)/b))

theorem scaled_laplace (f : ℝ → ℝ) (ha : 0 < a) :
    (∫ x, exp (-x) * f (x/a)) = a * laplace f a := by
  have e := Measure.integral_comp_div (fun y => E(a,y)*f y) a
  simp only [abs_of_pos ha,smul_eq_mul,mul_div_cancel₀ _ ha.ne'] at e
  exact e

theorem integral_scale (F : ℝ → ℝ → ℝ) (ha : 0 < a) (hb : 0 < b) :
    whole(F,a,b) = b * (a * laplace T(F,b) a) := by
  have e (x : ℝ) : (∫ y, k(F,a,b,x,y)) = b * (exp (-x) * laplace (F (x/a)) b) := by
    rw [integral_const_mul,scaled_laplace (F (x/a)) hb,mul_left_comm]
  simp_rw [e]
  rw [integral_const_mul]
  exact congrArg (b * ·) (scaled_laplace T(F,b) ha)

namespace OnQuadrant
variable (h : OnQuadrant F C)
include h

theorem whole_int (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => k(F,a,b,p.1,p.2)) (volume.prod volume) := by
  have m := h.measurable.comp ((measurable_fst.div_const a).prodMk (measurable_snd.div_const b))
  have w := weight_int (by norm_num : (0:ℝ) < 1)
  refine ((w.mul_prod w).mul_const C).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact ((measurable_fst.neg.exp).mul (measurable_snd.neg.exp.mul m)).aestronglyMeasurable
  obtain ⟨x,y⟩ := p
  have hx := weight_nonneg 1 x
  have hy := weight_nonneg 1 y
  have c : 0 ≤ C := (h.range 0 0).1.trans (h.range 0 0).2
  dsimp only
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le
    (mul_nonneg (exp_pos _).le (h.range _ _).1))]
  by_cases x₀ : 0 < x
  · by_cases y₀ : 0 < y
    · rw [indicator_of_mem (show x ∈ Ioi 0 from x₀),indicator_of_mem (show y ∈ Ioi 0 from y₀),
        one_mul,one_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.range _ _).2 (by positivity)
    rw [h.vanishes _ _ (.inr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp y₀) hb.le)),
      mul_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hx hy) c
  rw [h.vanishes _ _ (.inl (div_nonpos_of_nonpos_of_nonneg (not_lt.mp x₀) ha.le)),
    mul_zero,mul_zero]
  exact mul_nonneg (mul_nonneg hx hy) c

theorem shear (ha : 0 < a) (hb : 0 < b) :
    whole(F,a,b) = ∫ r, exp (-r) * slice(F,a,b,r) := by
  let f (x r : ℝ) := k(F,a,b,x,(-x+r))
  have i : Integrable (Function.uncurry f) (volume.prod volume) :=
    (measurePreserving_prod_neg_add volume volume).integrable_comp_of_integrable
      (h.whole_int ha hb)
  have e (x : ℝ) : (∫ r, f x r) = ∫ y, k(F,a,b,x,y) :=
    integral_add_left_eq_self (fun y => k(F,a,b,x,y)) (-x)
  simp_rw [← e]
  rw [integral_integral_swap i]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [f]
  rw [← mul_assoc,← exp_add,show -x + -(-x+r) = -r by ring]

end OnQuadrant
end HeightGeometry.Quadrant
