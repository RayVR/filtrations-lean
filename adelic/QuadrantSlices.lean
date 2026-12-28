import RayUniqueness

/-!
# Successive Laplace transforms on a quadrant

The functions may have jumps. Values are taken from the left
in the first coordinate and from the right in the second.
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

structure OnQuadrant (F : ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  measurable : Measurable (Function.uncurry F)
  range : ∀ x y, 0 ≤ F x y ∧ F x y ≤ C
  vanishes : ∀ x y, x ≤ 0 ∨ y ≤ 0 → F x y = 0
  left : ∀ x y, 0 < x → Tendsto (fun z => F z y) (𝓝[<] x) (𝓝 (F x y))
  right : ∀ x y, 0 < y → Tendsto (F x) (𝓝[>] y) (𝓝 (F x y))

namespace OnQuadrant
variable (h : OnQuadrant F C)
include h

theorem row (x : ℝ) : HalfLine (F x) :=
  ⟨h.measurable.comp (measurable_const.prodMk measurable_id),fun y => (h.range x y).1,
    fun y l => h.vanishes x y (.inr l),C,fun y => (h.range x y).2⟩

theorem column (hb : 0 < b) : HalfLine T(F,b) := by
  have m : Measurable fun p : ℝ × ℝ => E(b,p.2)*F p.1 p.2 :=
    (show Measurable (fun p : ℝ × ℝ => E(b,p.2)) by fun_prop).mul h.measurable
  refine ⟨m.stronglyMeasurable.integral_prod_right'.measurable,?_,?_,∫ y, C * W(b) y,?_⟩
  · exact fun x => integral_nonneg (fun y => mul_nonneg (exp_pos _).le (h.range x y).1)
  · intro x u
    simp [laplace,fun y => h.vanishes x y (.inl u)]
  intro x
  refine integral_mono ((h.row x).integrable hb) ((weight_int hb).const_mul C) fun y => ?_
  exact (le_trans (le_abs_self _) ((h.row x).major (fun r => (h.range x r).2) b y))

theorem column_left (hb : 0 < b) {x : ℝ} (pos : 0 < x) :
    Tendsto T(F,b) (𝓝[<] x) (𝓝 (laplace (F x) b)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => C * W(b) y)
    (Eventually.of_forall fun z => ((h.row z).integrable hb).aestronglyMeasurable)
    (Eventually.of_forall fun z => Eventually.of_forall fun y =>
      (h.row z).major (fun r => (h.range z r).2) b y) ((weight_int hb).const_mul _)
    (Eventually.of_forall fun y => (h.left x y pos).const_mul _)

theorem determine (k : OnQuadrant G D)
    (eq : ∀ a b : ℝ, 0 < a → 0 < b → laplace T(F,b) a = laplace T(G,b) a) :
    F = G := by
  funext x y
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · have s (b : ℝ) (hb : 0 < b) : laplace (F x) b = laplace (G x) b := by
        have ae := ray_unique (h.column hb) (k.column hb) fun a ha => eq a b ha hb
        exact tendsto_nhds_unique_of_frequently_eq (h.column_left hb hx) (k.column_left hb hx)
          (frequent_side isOpen_Iio (by simp) ae)
      exact tendsto_nhds_unique_of_frequently_eq (h.right _ _ hy) (k.right _ _ hy)
        (frequent_side isOpen_Ioi (by simp) (ray_unique (h.row _) (k.row _) s))
    exact (h.vanishes x y (.inr (le_of_not_gt hy))).trans (k.vanishes x y (.inr (le_of_not_gt hy))).symm
  exact (h.vanishes x y (.inl (le_of_not_gt hx))).trans (k.vanishes x y (.inl (le_of_not_gt hx))).symm

end OnQuadrant
end HeightGeometry.Quadrant
