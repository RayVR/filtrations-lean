import ScaleCeiling

/-!
# Which frame laws can arise from log volumes?

The answer is the same over every number field. For an arbitrary
distribution the test uses only its mean, its
essential upper bound, and one integral at that bound.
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


local notation "upper(" ρ ")" => (essSup id (ρ : Measure ℝ≥0))
local notation "range₀(" ρ "," b ")" => (Filter.Eventually (fun v => v ≤ b) (ae (ρ : Measure ℝ≥0)))
local notation "test(" ρ "," b ")" => (∫ v : ℝ≥0, gap (v / b) ∂(ρ : ProbabilityMeasure ℝ≥0))
variable {b : ℝ≥0}

theorem fixed_units {c : ℝ≥0} (hc : 0 < c) (m : mean₀(ρ) = 1)
    (w : RawRanks F (dilate ρ c⁻¹)) : C = c := by
  have e := normalization F w
  have pos := NNReal.coe_pos.mpr hc
  rw [dilate_mean,m,mul_one,NNReal.coe_inv,inv_pow,← div_eq_mul_inv,
    div_eq_one_iff_eq (pow_ne_zero _ pos.ne')] at e
  have s : C ^ 2 = c ^ 2 := NNReal.eq (by simpa only [NNReal.coe_pow] using e)
  simpa only [NNReal.sqrt_sq] using congrArg NNReal.sqrt s

theorem law_at_scale (K : Type) [Field K] [NumberField K]
    (m : mean₀(ρ) = 1) (u : range₀(ρ,b)) (l : Real.exp (-5) ≤ test(ρ,b)) :
    ∃ G : LocalLogVolumeFamily K, G.normalizingFactor ^ 2 = b ∧
      ∀ {η} (p : Prices.Allowed G.localLattices η),
        Tower.FrameLaw (Prices.realize G p) (Frame.rescaled ρ) := by
  let c := NNReal.sqrt b
  have e : c^2 = b := NNReal.sq_sqrt _
  have hc : 0 < c := NNReal.sqrt_pos.mpr (zero_lt_one.trans_le (mean_le_ceiling u m))
  have ub := (scaled_small (ρ := ρ) hc).mpr (by rwa [e])
  have lb : Real.exp (-5) ≤ ∫ v, gap v ∂(dilate ρ c⁻¹) := by rwa [scaled_gap,e]
  obtain ⟨G,h⟩ := realize_law ub lb K
  have eq := fixed_units G hc m h
  refine ⟨G,by rw [eq,e],fun {_} p => ?_⟩
  have k := (normalize_test G p).mpr h
  rw [eq,show dilate (dilate ρ c⁻¹) c = ρ by
    simpa using dilate_inverse (ρ := ρ) c⁻¹ (inv_ne_zero hc.ne')] at k
  exact k

theorem normalized_iff (K : Type) [Field K] [NumberField K] :
    (∃ G : LocalLogVolumeFamily K, ∀ {η} (p : Prices.Allowed G.localLattices η),
      Tower.FrameLaw (Prices.realize G p) (Frame.rescaled ρ)) ↔
    mean₀(ρ) = 1 ∧ range₀(ρ,upper(ρ)) ∧ Real.exp (-5) ≤ test(ρ,upper(ρ)) := by
  constructor
  · rintro ⟨G,h⟩
    obtain ⟨η,k,_⟩ := Prices.realize_extreme G 0
    exact ceiling_test G k (h k)
  rintro ⟨m,u,l⟩
  obtain ⟨G,_,k⟩ := law_at_scale K m u l
  exact ⟨G,k⟩

end HeightGeometry.Scales
