import MixtureSteps
import AverageFamily
import PureFrame

/-!
# Change the units of the random variance

A change by a factor c in the score multiplies its variance by c².
This also describes the public normalization of a log volume.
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
variable (c d : ℝ≥0)
local notation "T(" a ")" => (fun v : ℝ≥0 => (a:ℝ≥0)^2 * v)

def dilate (ρ : ProbabilityMeasure ℝ≥0) (c : ℝ≥0) := ρ.map T(c)

theorem dilate_map : (dilate ρ c : Measure ℝ≥0) = (ρ : Measure ℝ≥0).map T(c) := by
  exact ProbabilityMeasure.toMeasure_map _

theorem dilate_inverse (hc : c ≠ 0) : dilate (dilate ρ c) c⁻¹ = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [dilate_map,dilate_map,Measure.map_map (by fun_prop) (by fun_prop)]
  have e : T(c⁻¹) ∘ T(c) = id := by
    ext v
    simp [Function.comp_apply,hc]
  rw [e,Measure.map_id]

theorem mult_sample (v : ℝ≥0) (z : ℝ) :
    sample (c^2 * v,z) = c * sample (v,z) := by
  simp only [sample,NNReal.coe_mul,NNReal.coe_pow,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq c.coe_nonneg,mul_assoc]

theorem dilate_sample :
    (π((dilate ρ c),q)).map sample = (π(ρ,q)).map (fun p => (c:ℝ) * sample p) := by
  have m : Measurable T(c) := by fun_prop
  have h : π((dilate ρ c),q) = (π(ρ,q)).map (Prod.map T(c) id) := by
    rw [← Measure.map_prod_map _ _ m measurable_id,Measure.map_id,dilate_map]
  rw [h,Measure.map_map sample_measurable (m.prodMap measurable_id)]
  exact Measure.map_congr (Eventually.of_forall fun p => mult_sample c p.1 p.2)

theorem dilate_tail (hc : 0 < c) :
    (π((dilate ρ c),q)).real {p | x ≤ sample p} =
      (π(ρ,q)).real {p | x / c ≤ sample p} := by
  have e := congrArg (fun ν : Measure ℝ => ν.real (Ici x)) (dilate_sample (ρ := ρ) q c)
  rw [Measure.real_def,Measure.map_apply sample_measurable measurableSet_Ici,
    Measure.real_def,Measure.map_apply (sample_measurable.const_mul _) measurableSet_Ici] at e
  exact e.trans (congrArg (Measure.real (π(ρ,q)))
    (Set.ext fun p => (div_le_iff₀' (NNReal.coe_pos.mpr hc)).symm))

theorem dilate_mean (c : ℝ≥0) :
    (∫ v : ℝ≥0, (v:ℝ) ∂(dilate ρ c)) = (c:ℝ)^2 * ∫ v : ℝ≥0, (v:ℝ) ∂ρ := by
  rw [dilate_map,integral_map (by fun_prop) (by fun_prop)]
  simp only [NNReal.coe_mul,NNReal.coe_pow,integral_const_mul]

variable {K : Type} [Field K] (W : GaussianLogVolume K)

theorem positive_factor : 0 < W.normalizingFactor := by
  apply NNReal.coe_pos.mp
  change 0 < Real.sqrt (Real.log 2) / ‖W.filtration (block 1 {(2,0)})‖
  exact div_pos (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))) W.norm_filtration_coin_pos

end HeightGeometry.Scales
