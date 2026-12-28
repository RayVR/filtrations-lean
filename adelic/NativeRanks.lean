import ScaleDistribution

/-!
# Before and after normalization

A family of local log volumes has an intrinsic variance
distribution before normalization. The factor in the public
construction is fixed by the mean of this distribution.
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
variable {K : Type} [Field K] [NumberField K] (F : LocalLogVolumeFamily K)
  {η : F.model.Definable → ℝ} (p : Prices.Allowed F.localLattices η)
local notation "A₀" => (Prices.realize F p)
local notation "C" => (GaussianLogVolume.normalizingFactor (LocalLogVolumeFamily.toGaussianLogVolume F))
local notation "ν(" ρ ")" => (Frame.rescaled (dilate ρ C))
local notation "mean₀(" ρ ")" => (∫ v : ℝ≥0, (v:ℝ) ∂(ρ : ProbabilityMeasure ℝ≥0))


def RawRanks (F : LocalLogVolumeFamily K) (ρ : ProbabilityMeasure ℝ≥0) : Prop :=
  ∀ (ξ : Site →₀ ℝ) (t : ℝ), dim ((F.filtration (ofCoeffs ξ)).step t) =
    (π(ρ,Q(ξ))).real {p | t ≤ sample p}

theorem normalize_test :
    Tower.FrameLaw A₀ ν(ρ) ↔ RawRanks F ρ := by
  have h := positive_factor F.toGaussianLogVolume
  have l (ξ : Site →₀ ℝ) (t : ℝ) : dim (((A₀).filtration (ofCoeffs ξ)).step t) =
      dim ((F.filtration (ofCoeffs ξ)).step (t / C)) := by
    change dim ((F.filtration ((C) • ofCoeffs ξ)).step t) = _
    rw [F.filtration_smul,RealFiltration.step_smul h.ne']
  have r (ξ : Site →₀ ℝ) (t : ℝ) : (((ν(ρ)) : Measure (Site → ℝ)).map
      (fun ω => Finsupp.linearCombination ℝ ω ξ)).real (Ici t) =
      (π(ρ,Q(ξ))).real {p | t / C ≤ sample p} := by
    rw [rescaled_projection,Measure.real_def,Measure.map_apply sample_measurable measurableSet_Ici]
    exact dilate_tail Q(ξ) t C h
  refine ⟨fun w ξ t => ?_,fun w ξ t => ?_⟩
  · have e := w ξ (t*C)
    rw [l,r,mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr h).ne'] at e
    exact e
  rw [l,r,w]

theorem native_exists : ∃! ρ : ProbabilityMeasure ℝ≥0, RawRanks F ρ := by
  obtain ⟨η,p,_⟩ := Prices.realize_extreme F 0
  have c := (positive_factor F.toGaussianLogVolume).ne'
  obtain ⟨σ,i,e,h⟩ := Frame.frame_exists (Prices.realize F p)
  have inv (τ : ProbabilityMeasure ℝ≥0) : dilate (dilate τ (C)⁻¹) C = τ := by
    simpa using dilate_inverse (ρ := τ) (C)⁻¹ (inv_ne_zero c)
  refine ⟨dilate σ (C)⁻¹,(normalize_test _ p).mp ?_,fun τ k => ?_⟩
  · rw [inv]
    exact h
  have eq := Frame.variance_unique (Prices.realize F p) ((normalize_test _ p).mpr k) h
  rw [← eq,dilate_inverse _ c]

theorem normalization (h : RawRanks F ρ) :
    ((C):ℝ)^2 * mean₀(ρ) = 1 := by
  obtain ⟨η,p,_⟩ := Prices.realize_extreme F 0
  obtain ⟨σ,i,e,w⟩ := Frame.frame_exists (Prices.realize F p)
  have eq := Frame.variance_unique (Prices.realize F p) ((normalize_test _ p).mpr h) w
  rw [← dilate_mean,eq]
  exact e

include small in
theorem realize_law (lower : Real.exp (-5) ≤ ∫ v, gap v ∂ρ) (K : Type) [Field K] [NumberField K] :
    ∃ F : LocalLogVolumeFamily K, RawRanks F ρ := by
  obtain ⟨F,h⟩ := simultaneous_pairs small lower K
  refine ⟨F,fun ξ t => ?_⟩
  simpa only [one_smul] using! raw_step small t (1:LocalPerm) ξ F.toGaussianLogVolume
    (fun g u r s => (h g u r s).1)

end HeightGeometry.Scales
