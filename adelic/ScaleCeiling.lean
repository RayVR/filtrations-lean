import GapMonotone
import NativePairs

/-!
# Recover the variance ceiling from a normalized distribution

The raw upper and lower tests both hold at the essential
supremum of the normalized variance if any scale works.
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

theorem mean_le_ceiling (h : range₀(ρ,b)) (e : mean₀(ρ) = 1) : 1 ≤ b := by
  have i : Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ := by
    by_contra ne
    rw [integral_undef ne] at e
    norm_num at e
  have k := integral_mono_ae i (integrable_const (b:ℝ)) (h.mono fun v hv => NNReal.coe_le_coe.mpr hv)
  rw [e,integral_const,probReal_univ,one_smul] at k
  exact_mod_cast k

theorem best_ceiling (h : range₀(ρ,b)) :
    range₀(ρ,upper(ρ)) ∧ upper(ρ) ≤ b := by
  exact ⟨ae_le_essSup (f := id) ⟨b,h⟩,essSup_le_of_ae_le (f := id) b h⟩

theorem scaled_small {c : ℝ≥0} (hc : 0 < c) :
    range₀((dilate ρ c⁻¹),1) ↔ range₀(ρ,c^2) := by
  rw [dilate_map,ae_map_iff (by fun_prop) measurableSet_Iic]
  exact eventually_congr (Eventually.of_forall fun v => by
    rw [inv_pow,inv_mul_le_iff₀ (pow_pos hc _),mul_one])

theorem scaled_gap (c : ℝ≥0) :
    (∫ v, gap v ∂(dilate ρ c⁻¹)) = test(ρ,c^2) := by
  rw [dilate_map,integral_map (by fun_prop) gap_mono.measurable.aestronglyMeasurable]
  simp only [inv_pow,div_eq_inv_mul]

theorem ceiling_test (h : Tower.FrameLaw A₀ (Frame.rescaled ρ)) :
    mean₀(ρ) = 1 ∧ range₀(ρ,upper(ρ)) ∧ Real.exp (-5) ≤ test(ρ,upper(ρ)) := by
  obtain ⟨σ,raw,_⟩ := native_exists F
  have eq := Frame.variance_unique A₀ ((normalize_test F p).mpr raw) h
  have m : mean₀(ρ) = 1 := by rw [← eq,dilate_mean,normalization F raw]
  have pos := positive_factor F.toGaussianLogVolume
  have r : RawRanks F (dilate ρ (C)⁻¹) := by rwa [← eq,dilate_inverse _ pos.ne']
  have u := (scaled_small pos).mp (native_support F r)
  obtain ⟨v,l⟩ := best_ceiling u
  have a := native_gap F r
  rw [scaled_gap] at a
  exact ⟨m,v,a.trans (test_le ρ (zero_lt_one.trans_le (mean_le_ceiling v m)) l)⟩

end HeightGeometry.Scales
