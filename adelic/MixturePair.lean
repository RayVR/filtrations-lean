import AverageGaussian
import NormalMixture

/-!
# The expected maximum under the product law

The variance and a centered normal of fixed nominal variance
are independent. The score is their product after a square root.
-/

noncomputable section
open NumberField ValuedModule RankModule Filter Topology Set
  MeasureTheory ProbabilityTheory Discrete Discrete.PartitionProfile Gaussian
open scoped NNReal
namespace HeightGeometry.Scales
open Lines Mixture

variable {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  (q : ℝ≥0) (x z : ℝ)
local notation "γ" => (gaussianReal 0 q)
local notation "π(" ρ "," q ")" =>
  (Measure.prod (ρ : Measure ℝ≥0) (gaussianReal 0 q))
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "Q(" ξ ")" => (NNReal.mk (siteVariance ξ) siteVariance_nonneg)

theorem conditional_law (v : ℝ≥0) :
    (γ).map (fun z => sample (v,z)) = gaussianReal 0 (v*q) := by
  change (γ).map (fun z => Real.sqrt (v:ℝ) * z) = _
  rw [gaussianReal_map_const_mul,mul_zero]
  have h : NNReal.mk ((Real.sqrt (v:ℝ)) ^ 2) (sq_nonneg _) = v :=
    NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  rw [h]

theorem conditional_max (v : ℝ≥0) :
    normalMax (v*q) x z = ∫ u, max (x + sample (v,u)) z ∂γ := by
  rw [normalMax,← conditional_law,integral_map (by unfold sample; fun_prop) (by fun_prop)]

include small

theorem sample_integrable :
    Integrable sample π(ρ,q) :=
  (bounded_integral small (show Continuous (fun v : ℝ≥0 => Real.sqrt (v:ℝ)) by fun_prop)).mul_prod
    (show Integrable id γ from (memLp_id_gaussianReal 1).integrable (by simp))

theorem mixture_max :
    Integrable (fun v => normalMax (v*q) x z) ρ ∧
    (∫ v, normalMax (v*q) x z ∂ρ) = ∫ p, max (x + sample p) z ∂π(ρ,q) := by
  have i : Integrable (fun p => max (x + sample p) z) π(ρ,q) :=
    ((integrable_const _).add (sample_integrable small q)).sup (integrable_const _)
  simp_rw [conditional_max]
  exact ⟨i.integral_prod_left,(integral_prod _ i).symm⟩

theorem scale_max (n : ℕ) :
    (∫ v, normalMax (v*(NNReal.mk ((n:ℝ)^2) (sq_nonneg _) * q)) (n*x) z ∂ρ) =
      ∫ p, max (n*(x+sample p)) z ∂π(ρ,q) := by
  have i : Integrable (fun p => max (n*(x+sample p)) z) π(ρ,q) :=
    (((integrable_const x).add (sample_integrable small q)).const_mul (n:ℝ)).sup (integrable_const z)
  rw [integral_prod _ i]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [mul_left_comm v,Lines.max_scale,← conditional_law,integral_map
    (by unfold sample; fun_prop) (by fun_prop)]

end HeightGeometry.Scales
