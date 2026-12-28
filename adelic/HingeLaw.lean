import HingeProjection
import PositiveDirections

/-!
# The law behind all support prices

The constant coordinate is positive almost everywhere.
Weight each direction by this coordinate and divide the
direction by it. The one-dimensional tests then identify
the joint law. This determines the integral of every
measurable positively homogeneous function.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology MeasureTheory

namespace HeightGeometry.Joins
variable {I J X : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype X]
  {L : Type*} [Lattice L] [MetricLattice L]

local notation "Vec" => (X → ℝ)
local notation "Dir" => (Subtype (· ∈ Metric.sphere (0 : X → ℝ) 1))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

open scoped NNReal ENNReal

variable {e : X → ℝ} {Y : Ω → X → ℝ} {μ : Measure (Subtype (· ∈ Metric.sphere (0 : X → ℝ) 1))}
  [IsFiniteMeasure μ] (iy : ∀ x, Integrable (fun ω => x ⬝ᵥ Y ω) P)
  (anchor : ∀ ω, e ⬝ᵥ Y ω = 1)
  (matchH : ∀ x : X → ℝ, (∫ z, max 0 (x ⬝ᵥ z.val) ∂μ) = ∫ ω, max 0 (x ⬝ᵥ Y ω) ∂P)
include iy anchor matchH

theorem homogeneous (hy : Measurable Y) (F : Vec → ℝ) (hf : Measurable F)
    (scale : ∀ a : ℝ, 0 ≤ a → ∀ v, F (a • v) = a*F v) :
    (∫ z, F z.val ∂μ) = ∫ ω, F (Y ω) ∂P := by
  let _ : CompactSpace Dir := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let w (z : Dir) := (e ⬝ᵥ z.val).toNNReal
  let Z (z : Dir) := (e ⬝ᵥ z.val)⁻¹ • z.val
  let ν := μ.withDensity fun z => (w z : ℝ≥0∞)
  have pos := positive_direction iy anchor matchH
  have ce : Continuous (fun z : Dir => e ⬝ᵥ z.val) := continuous_const.dotProduct continuous_subtype_val
  have mw : Measurable w := ce.measurable.real_toNNReal
  have mz : Measurable Z := ce.measurable.inv.smul continuous_subtype_val.measurable
  have idz : ∀ᵐ z ∂μ, (w z:ℝ) • Z z = z.val := by
    filter_upwards [pos] with z h
    unfold w Z
    rw [Real.coe_toNNReal _ h.le,smul_inv_smul₀ h.ne']
  have iw : Integrable (fun z => (w z:ℝ)) μ := by
    have all : Continuous (fun z : Dir => (w z:ℝ)) := NNReal.continuous_coe.comp (continuous_real_toNNReal.comp ce)
    exact all.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fin : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity ((lintegral_coe_eq_integral w iw).trans_ne ENNReal.ofReal_ne_top)
  have iz (x : Vec) : Integrable (fun z => x ⬝ᵥ Z z) ν := by
    unfold ν
    rw [integrable_withDensity_iff_integrable_smul mw]
    have i : Integrable (fun z => x ⬝ᵥ z.val) μ :=
      (evaluate X x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply i.congr
    filter_upwards [idz] with z h
    rw [NNReal.smul_def,← dotProduct_smul,h]
  have unit : ∀ᵐ z ∂ν, e ⬝ᵥ Z z = 1 := by
    apply (withDensity_absolutelyContinuous μ _).ae_le
    filter_upwards [pos] with z h
    unfold Z
    rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ h.ne']
  have exchange (g : Vec → ℝ) (sc : ∀ a : ℝ, 0 ≤ a → ∀ v, g (a • v) = a*g v) :
      (∫ z, g (Z z) ∂ν) = ∫ z, g z.val ∂μ := by
    unfold ν
    rw [integral_withDensity_eq_integral_smul mw]
    apply integral_congr_ae
    filter_upwards [idz] with z h
    rw [NNReal.smul_def,smul_eq_mul,← sc _ (w z).coe_nonneg,h]
  have calls (x : Vec) :
      (∫ z, max 0 (x ⬝ᵥ Z z) ∂ν) = ∫ ω, max 0 (x ⬝ᵥ Y ω) ∂P := by
    refine (exchange (fun v => max 0 (x ⬝ᵥ v)) ?_).trans (matchH x)
    intro a ha v
    rw [dotProduct_smul,smul_eq_mul,mul_max_of_nonneg _ _ ha,mul_zero]
  have law := joint_distribution mz hy (same_projections mz hy iz iy unit anchor calls)
  rw [← exchange F scale,← integral_map mz.aemeasurable hf.aestronglyMeasurable,law,
    integral_map hy.aemeasurable hf.aestronglyMeasurable]

end HeightGeometry.Joins
