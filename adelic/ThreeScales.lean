import Superposition

/-!
# Two variance distributions with the same mean standard deviation

The squared standard deviations are (3/2, 3/2, 0) and
(1/6, 1/6, 8/3). Both triples have mean one.
-/

noncomputable section
open NumberField ValuedModule RankModule Filter Topology Set
  MeasureTheory ProbabilityTheory Discrete Discrete.PartitionProfile Gaussian
open scoped NNReal
namespace HeightGeometry.Scales
open Tower Gaussian.RankFamily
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

variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ} (h : Slopes.Admissible μ)
  {a : (Slopes.family h).model.Definable → ℝ} (k : Prices.Allowed (Slopes.family h).localLattices a)
local notation "source" => (Slopes.family h)
local notation "base" => (Prices.realize source k)
local notation "ratio(" ρ ")" =>
  (∫ v : ℝ≥0, ((NNReal.sqrt v):ℝ) ∂(ρ : ProbabilityMeasure ℝ≥0))

open scoped ENNReal
local notation "third₀" => (ENNReal.ofReal (1/3))
local notation "a₀" => ((3:ℝ≥0)/2)
local notation "a₁" => ((1:ℝ≥0)/6)
local notation "a₂" => ((8:ℝ≥0)/3)

def third (x y : ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  ⟨third₀ • (Measure.dirac x + Measure.dirac x + Measure.dirac y),⟨by
    rw [_root_.smul_apply,smul_eq_mul,_root_.add_apply,_root_.add_apply,
      Measure.dirac_apply_of_mem (mem_univ _),Measure.dirac_apply_of_mem (mem_univ _),
      mul_add,mul_add,mul_one,← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩⟩

local notation "lhs₀" => (third a₀ 0)
local notation "rhs₀" => (third a₁ a₂)

theorem third_average (x y : ℝ≥0) (f : ℝ≥0 → ℝ) :
    (∫ u, f u ∂(third x y)) = (f x + f x + f y)/3 := by
  have i : Integrable f (Measure.dirac x) := integrable_dirac (by finiteness)
  change (∫ u, f u ∂(third₀ • (Measure.dirac x + Measure.dirac x + Measure.dirac y))) = _
  rw [integral_smul_measure,integral_add_measure (i.add_measure i)
    (integrable_dirac (by finiteness)),integral_add_measure i i,integral_dirac,integral_dirac,
    ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
  ring

theorem third_ae {x y : ℝ≥0} {p : ℝ≥0 → Prop} (hx : p x) (hy : p y) :
    ∀ᵐ u ∂(third x y : Measure ℝ≥0), p u := by
  rw [ae_iff]
  change (third₀ • (Measure.dirac x + Measure.dirac x + Measure.dirac y) :
    Measure ℝ≥0) {v | ¬ p v} = 0
  simp [_root_.smul_apply,_root_.add_apply,Measure.dirac_apply,Set.indicator,hx,hy]

theorem triples :
    mean₀(lhs₀) = 1 ∧ mean₀(rhs₀) = 1 ∧
    range₀(lhs₀,a₀) ∧ range₀(rhs₀,a₂) ∧
    Real.exp (-5) ≤ test(lhs₀,a₀) ∧ Real.exp (-5) ≤ test(rhs₀,a₂) ∧
    ratio(lhs₀) = ratio(rhs₀) ∧ lhs₀ ≠ rhs₀ := by
  refine ⟨?_,?_,third_ae le_rfl (by norm_num),third_ae
    (by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; norm_num) le_rfl,?_,?_,?_,?_⟩
  · rw [third_average]
    norm_num
  · rw [third_average]
    norm_num
  · rw [third_average,div_self (by norm_num : a₀ ≠ 0),zero_div]
    linarith [gap_one,Real.exp_pos (-5),gap_nonneg 1,gap_nonneg 0]
  · rw [third_average,div_self (by norm_num : a₂ ≠ 0)]
    linarith [gap_one,Real.exp_pos (-5),gap_nonneg (a₁/a₂)]
  · have m : NNReal.sqrt a₀ = 3 * NNReal.sqrt a₁ := by
      rw [← NNReal.sqrt_sq 3,← NNReal.sqrt_mul]
      norm_num
    have n : NNReal.sqrt a₂ = 4 * NNReal.sqrt a₁ := by
      rw [← NNReal.sqrt_sq 4,← NNReal.sqrt_mul]
      norm_num
    rw [third_average,third_average,m,n,NNReal.sqrt_zero]
    push_cast
    ring
  intro eq
  have r := third_ae (p := fun v => 0 < v) (by norm_num : 0 < a₁) (by norm_num : 0 < a₂)
  rw [← eq,ae_iff] at r
  change (third₀ • (Measure.dirac a₀ + Measure.dirac a₀ + Measure.dirac 0) :
    Measure ℝ≥0) {v | ¬ 0 < v} = 0 at r
  norm_num [_root_.smul_apply,_root_.add_apply,Measure.dirac_apply,Set.indicator] at r

end HeightGeometry.Scales
