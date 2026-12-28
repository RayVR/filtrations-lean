import ArrayProduct

/-!
# Simultaneous normal approximation

Each array has its own empirical second moment.
The limit of products retains their joint distribution.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]

theorem int_product (a : ι → Ω → ℂ) (ha : ∀ i, Integrable (a i) P)
    (h : ∀ i ω, ‖a i ω‖ ≤ 1) : Integrable (fun ω => ∏ i, a i ω) P := by
  refine (integrable_const (1:ℝ)).mono' ?_ (.of_forall fun ω =>
    small_product _ _ (fun i => h i ω))
  simpa only [Finset.prod_fn] using
    (univ.aestronglyMeasurable_prod (f := a) (fun i _ => (ha i).aestronglyMeasurable))

theorem replace_limit (a b : ι → ℕ → Ω → ℂ)
    (ha : ∀ i k, Integrable (a i k) P) (hb : ∀ i k, Integrable (b i k) P)
    (la : ∀ i k ω, ‖a i k ω‖ ≤ 1) (lb : ∀ i k ω, ‖b i k ω‖ ≤ 1)
    (h : ∀ i, Tendsto (fun k => ∫ ω, ‖a i k ω - b i k ω‖ ∂P) atTop (𝓝 0))
    {z : ℂ} (eq : Tendsto (fun k => ∫ ω, ∏ i, a i k ω ∂P) atTop (𝓝 z)) :
    Tendsto (fun k => ∫ ω, ∏ i, b i k ω ∂P) atTop (𝓝 z) := by
  have e := tendsto_finsetSum univ (fun i _ => h i)
  rw [sum_const_zero] at e
  rw [tendsto_iff_dist_tendsto_zero] at eq ⊢
  have bdd := e.add eq
  rw [zero_add] at bdd
  refine squeeze_zero (fun _ => dist_nonneg) (fun k =>
    (dist_triangle _ (∫ ω, ∏ i, a i k ω ∂P) _).trans (add_le_add ?_ le_rfl)) bdd
  have left := int_product _ (fun i => ha i k) (fun i => la i k)
  have right := int_product _ (fun i => hb i k) (fun i => lb i k)
  let y (i) (ω) := ‖a i k ω - b i k ω‖
  have yi (i) : Integrable (y i) P := ((ha i k).sub (hb i k)).norm
  rw [dist_eq_norm,← integral_sub right left]
  · refine (norm_integral_le_of_norm_le
      (integrable_finsetSum univ fun i _ => yi i) (.of_forall fun ω => ?_)).trans_eq
      (integral_finsetSum _ fun i _ => yi i)
    rw [norm_sub_rev]
    exact product_difference _ _ _ (fun i => la i k ω) (fun i => lb i k ω)

variable {X : ι → ℕ → Ω → ℝ} {Y : ι → Ω → ℝ}

theorem factors_limit (h : ∀ i, Dyadic P (X i) (Y i)) (hx : ∀ i j, Measurable (X i j))
    (hy : ∀ i, Measurable (Y i)) (hi : ∀ i, Integrable (Y i) P)
    (hs : ∀ i, Integrable (fun ω => Y i ω ^ 2) P) (t : ι → ℝ)
    {z : ℂ} (eq : ∀ k, (∫ ω, ∏ i, blockPhase (X i) (t i) k ω ∂P) = z) :
    Tendsto (fun k => ∫ ω, ∏ i, (factor (t i) (variances (X i) k ω):ℂ) ∂P) atTop (𝓝 z) :=
  replace_limit (fun i k => blockPhase (X i) (t i) k)
    (fun i k ω => (factor (t i) (variances (X i) k ω):ℂ))
    (fun i k => ((h i).row_average (grid k) (t i) (k := k) (Fintype.card_fin _)).1)
    (fun i k => by exact (factor_integrable (P := P) (hx i) (t i) k).ofReal (𝕜 := ℂ))
    (fun _ _ _ => product_norm _)
    (fun _ _ _ => by rw [Complex.norm_real]; exact factor_bound _ _)
    (fun i => block_limit (h i) (hx i) (hy i) (hi i) (hs i) (t i))
    (tendsto_const_nhds.congr fun k => (eq k).symm)

end HeightGeometry.Mixture
