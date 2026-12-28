import GapBounds

/-!
# The most permissive scale

For each realization of the standard normal the drop is
nondecreasing in the variance. The sharpest test uses the
smallest essential upper bound on the variance.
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

theorem drop_formula (u : ℝ) :
    dropAt u = min (max (-1-u) 0) 5 := by
  unfold dropAt
  rcases le_total 0 (1+u) with l|l
  · rw [max_eq_left l,max_eq_left (by linarith : -5 ≤ 1+u),
      max_eq_right (by linarith : -1-u ≤ 0),min_eq_left (by norm_num : (0:ℝ) ≤ 5)]
    ring
  rw [max_eq_right l,max_eq_left (by linarith : 0 ≤ -1-u)]
  rcases le_total (-5) (1+u) with h|h
  · rw [max_eq_left h,min_eq_left (by linarith : -1-u ≤ 5)]
    ring
  rw [max_eq_right h,min_eq_right (by linarith : 5 ≤ -1-u)]
  ring

theorem gap_mono : Monotone gap := by
  intro a b h
  have m : Measurable dropAt := by unfold dropAt; fun_prop
  have d (v : ℝ≥0) : Integrable (fun z => dropAt (sample (v,z))) (gaussianReal 0 12) ∧
      (∫ z, dropAt (sample (v,z)) ∂gaussianReal 0 12) = gap v := by
    have u := drop_integral (v*12)
    have p : AEMeasurable (fun z => sample (v,z)) (gaussianReal 0 12) :=
      (sample_measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
    change _ ∧ _ = normalMax (v*12) 1 0 - normalMax (v*12) 1 (-5)
    rw [← u.2,← conditional_law,integral_map p m.aestronglyMeasurable]
    exact ⟨(integrable_map_measure m.aestronglyMeasurable p).mp
      (by rw [conditional_law]; exact u.1),rfl⟩
  rw [← (d a).2,← (d b).2]
  apply integral_mono (d a).1 (d b).1
  intro z
  dsimp only
  rw [drop_formula,drop_formula]
  apply min_le_min _ le_rfl
  rcases le_total z 0 with u|u
  · exact max_le_max (sub_le_sub_left
      (mul_le_mul_of_nonpos_right (Real.sqrt_le_sqrt h) u) _) le_rfl
  have pos : 0 ≤ sample (a,z) := mul_nonneg (Real.sqrt_nonneg _) u
  exact max_le (by linarith [le_max_right (-1-sample (b,z)) 0]) (le_max_right _ _)

theorem gap_bound (v : ℝ≥0) : gap v ≤ 5 := by
  rw [gap,← (drop_integral (v*12)).2]
  exact (integral_mono (drop_integral _).1 (integrable_const _)
    (show dropAt ≤ fun _ => 5 from fun z => (drop_formula z).trans_le (min_le_right _ _))).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])

theorem gap_int (ρ : ProbabilityMeasure ℝ≥0) (b : ℝ≥0) :
    Integrable (fun v => gap (v / b)) ρ := by
  apply Integrable.mono' (integrable_const 5)
    (gap_mono.measurable.comp (measurable_id.div_const b)).aestronglyMeasurable
  exact Eventually.of_forall fun v => by
    change ‖gap (v / b)‖ ≤ 5
    rw [Real.norm_eq_abs,abs_of_nonneg (gap_nonneg _)]
    exact gap_bound _

theorem test_le {a : ℝ≥0} (ρ : ProbabilityMeasure ℝ≥0) (ha : 0 < a) (le : a ≤ b) :
    test(ρ,b) ≤ test(ρ,a) := by
  exact integral_mono (gap_int ρ b) (gap_int ρ a)
    fun v => gap_mono (div_le_div_of_nonneg_left (by positivity) ha le)

end HeightGeometry.Scales
