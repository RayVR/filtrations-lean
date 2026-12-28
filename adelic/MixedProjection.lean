import StandardScore

/-!
# A common random multiple of all Gaussian coordinates

The scale is independent of the entire Gaussian family.
It can have an atom at zero.
-/

noncomputable section
open NumberField Discrete Discrete.PartitionProfile MeasureTheory ProbabilityTheory
  Function Filter Topology
open scoped NNReal
namespace HeightGeometry.Frame
open Mixture FlatLaw
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "Samples" => (ℝ≥0 × (Site → ℝ))
local notation "μ(" ρ ")" => (Measure.prod (↑ρ : Measure ℝ≥0) SiteLaw.law)
local notation "lin(" ξ "," ω ")" => (Finsupp.linearCombination ℝ (Prod.snd ω) ξ)
local notation "scale(" ω ")" => (Real.sqrt (Prod.fst (ω : Samples):ℝ≥0))
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))

theorem mixed_measurable (ξ : Site →₀ ℝ) :
    Measurable (fun ω : Samples => scale(ω) * lin(ξ,ω)) := by
  have m : Measurable (fun ω : Site → ℝ => Finsupp.linearCombination ℝ ω ξ) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  exact Measurable.mul (by fun_prop) (m.comp measurable_snd)

theorem mixed_projection (ξ : Site →₀ ℝ) :
    IdentDistrib (fun p => q(ξ) * sample p)
      (fun ω : Samples => scale(ω) * lin(ξ,ω)) (joint ρ) μ(ρ) := by
  let x := fun z : Site → ℝ => Finsupp.linearCombination ℝ z ξ
  let y := fun z : ℝ => q(ξ) * z
  have mx : Measurable x :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have my : Measurable y := measurable_const.mul measurable_id
  have e : (gaussianReal 0 1).map y = SiteLaw.law.map x := by
    unfold x y
    rw [gaussianReal_map_const_mul,mul_zero,mul_one,SiteLaw.projection]
    congr 1
    exact NNReal.eq (Real.sq_sqrt siteVariance_nonneg)
  refine ⟨(sample_measurable.const_mul _).aemeasurable,(mixed_measurable ξ).aemeasurable,?_⟩
  have f : (joint ρ).map (Prod.map id y) = (μ(ρ)).map (Prod.map id x) := by
    unfold joint
    rw [← Measure.map_prod_map _ _ measurable_id my,← Measure.map_prod_map _ _ measurable_id mx,e]
  have g := congrArg (fun σ : Measure (ℝ≥0 × ℝ) => σ.map sample) f
  simp only [Measure.map_map sample_measurable (measurable_id.prodMap my),
    Measure.map_map sample_measurable (measurable_id.prodMap mx)] at g
  have r : (fun p => q(ξ) * sample p) = sample ∘ Prod.map id y := by
    funext p
    change q(ξ) * (Real.sqrt (p.1:ℝ) * p.2) = _ * (q(ξ) * p.2)
    exact mul_left_comm _ _ _
  rw [r]
  exact g

end HeightGeometry.Frame
