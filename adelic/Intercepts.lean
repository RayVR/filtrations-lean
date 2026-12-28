import QuadrantIntegral

/-!
# The integrals on segments between the positive axes suffice

An intercept can approach zero or increase without bound.
There is no need for measurements at positive slopes.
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

local notation "line₀(" F "," a "," b ")" =>
  (∫ t in Ioo (0:ℝ) 1, F (a*t) (b*(1-t)))

namespace OnQuadrant
variable (h : OnQuadrant F C)
include h

theorem no_slice (ha : 0 < a) (hb : 0 < b) {r : ℝ} (hr : r ≤ 0) :
    slice(F,a,b,r) = 0 := by
  have eq (x : ℝ) : F (x/a) ((-x+r)/b) = 0 := by
    rcases le_total x 0 with k|k
    · exact h.vanishes _ _ (.inl (div_nonpos_of_nonpos_of_nonneg k ha.le))
    exact h.vanishes _ _ (.inr (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le))
  simp [eq]

theorem only_segment (ha : 0 < a) (hb : 0 < b) :
    (∫ t : ℝ, F (a*t) (b*(1-t))) = line₀(F,a,b) := by
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases e : t ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem e]
  rw [indicator_of_notMem e]
  apply h.vanishes
  rcases le_or_gt t 0 with l|l
  · exact .inl (mul_nonpos_of_nonneg_of_nonpos ha.le l)
  have k : 1 ≤ t := not_lt.mp (fun ht => e ⟨l,ht⟩)
  exact .inr (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr k))

theorem to_segment (ha : 0 < a) (hb : 0 < b) {r : ℝ} (hr : 0 < r) :
    slice(F,a,b,r) = r * line₀(F,(r/a),(r/b)) := by
  have e := Measure.integral_comp_div (fun t : ℝ => F ((r/a)*t) ((r/b)*(1-t))) r
  rw [abs_of_pos hr,smul_eq_mul,h.only_segment (div_pos hr ha) (div_pos hr hb)] at e
  refine Eq.trans ?_ e
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  congr 1 <;> field_simp
  ring

theorem segments (k : OnQuadrant G D)
    (eq : ∀ a b : ℝ, 0 < a → 0 < b → line₀(F,a,b) = line₀(G,a,b)) :
    F = G := by
  apply h.determine k
  intro a b ha hb
  apply mul_left_cancel₀ ha.ne'
  apply mul_left_cancel₀ hb.ne'
  rw [← integral_scale F ha hb,← integral_scale G ha hb,h.shear ha hb,k.shear ha hb]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rcases lt_or_ge 0 r with l|l
  · rw [h.to_segment ha hb l,k.to_segment ha hb l,eq _ _ (div_pos l ha) (div_pos l hb)]
  rw [h.no_slice ha hb l,k.no_slice ha hb l]

end OnQuadrant
end HeightGeometry.Quadrant
