import GapBounds

/-!
# A continuum of actual models over each number field

Before normalization take an equal mixture of variances 1 and v.
Every v in the unit interval meets the product and tail tests.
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

open scoped ENNReal
variable (v : ℝ≥0)
local notation "half₀" => (ENNReal.ofReal (1/2))

def two (x y : ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  ⟨half₀ • (Measure.dirac x + Measure.dirac y),⟨by
    rw [_root_.smul_apply,smul_eq_mul,_root_.add_apply,Measure.dirac_apply_of_mem
      (mem_univ _),Measure.dirac_apply_of_mem (mem_univ _),mul_add,mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩⟩

theorem two_integral (x y : ℝ≥0) (f : ℝ≥0 → ℝ) :
    (∫ u, f u ∂(two x y)) = (f x + f y)/2 := by
  change (∫ u, f u ∂(half₀ • (Measure.dirac x + Measure.dirac y))) = _
  rw [integral_smul_measure,integral_add_measure (integrable_dirac (by finiteness))
    (integrable_dirac (by finiteness)),integral_dirac,integral_dirac,
    ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
  ring

theorem two_dilate (x y c : ℝ≥0) :
    dilate (two x y) c = two (c^2*x) (c^2*y) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [dilate_map]
  change (half₀ • (Measure.dirac x + Measure.dirac y)).map _ = _
  rw [Measure.map_smul,Measure.map_add _ _ (by fun_prop),Measure.map_dirac,
    Measure.map_dirac]
  rfl
  fun_prop

theorem two_small (h : v ≤ 1) : ∀ᵐ u ∂(two 1 v : Measure ℝ≥0), u ≤ 1 := by
  rw [ae_iff]
  change (half₀ • (Measure.dirac 1 + Measure.dirac v) : Measure ℝ≥0) {u | ¬ u ≤ 1} = 0
  simp [_root_.smul_apply,_root_.add_apply,Measure.dirac_apply,Set.indicator,h]

theorem two_gap : Real.exp (-5) ≤ ∫ u, gap u ∂(two 1 v) := by
  rw [two_integral]
  linarith only [gap_one,gap_nonneg v,Real.exp_pos (-5)]

theorem two_law (K : Type) [Field K] [NumberField K] (h : v ≤ 1) :
    ∃ F : LocalLogVolumeFamily K, RawRanks F (two 1 v) :=
  realize_law (two_small v h) (two_gap v) K

theorem two_mass {x y : ℝ≥0} {s : Set ℝ≥0} (hx : x ∈ s) (hy : y ∉ s) :
    (two x y : Measure ℝ≥0).real s = 1/2 := by
  change (half₀ • (Measure.dirac x + Measure.dirac y)).real s = _
  rw [Measure.real_def,_root_.smul_apply,smul_eq_mul,_root_.add_apply,
    Measure.dirac_apply_of_mem hx,Measure.dirac_apply,indicator_of_notMem hy,add_zero,mul_one,
    ENNReal.toReal_ofReal (by norm_num)]

end HeightGeometry.Scales
