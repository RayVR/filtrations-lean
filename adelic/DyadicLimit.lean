import BlockComparison
import VarianceLimit

/-!
# The dyadic law determines a mixture of normal characteristic functions

Use M rows and M² columns. The mean error tends to zero
as M increases through powers of two. The same arrays work
for all real frequencies.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
  {u v : ℝ}


/-- An array with M rows and M² columns, for M = 2^k. -/
def grid (k : ℕ) : Fin (2^k) × Fin (2^(k+k)) ↪ ℕ :=
  (Fin.valEmbedding.prodMap Fin.valEmbedding).trans Nat.pairEquiv.toEmbedding

/-- The empirical second moment on the entire array. -/
def variances (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ≥0 :=
  ⟨meanSquare (array (grid k) X ω),meanSquare_nonneg _⟩

/-- The characteristic function of one draw from each row, with the array fixed. -/
def blockPhase (X : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) (ω : Ω) : ℂ :=
  product (normalized (array (grid k) X ω) t)

theorem compare_scaled (h : Dyadic P X Y) (hx : ∀ i, Measurable (X i))
    (hy : Measurable Y) (hi : Integrable Y P) (hs : Integrable (fun ω => Y ω ^ 2) P)
    (t : ℝ) (k : ℕ) :
    (∫ ω, ‖blockPhase X t k ω - (factor t (variances X k ω) : ℂ)‖ ∂P) ≤
      (√((2^k:ℕ):ℝ))⁻¹ * (∫ ω, |t * Y ω| ∂P) + ∫ ω, totalError (2^k) (t * Y ω) ∂P := by
  have st : Integrable (fun ω => (t * Y ω)^2) P := by
    simpa only [mul_pow] using hs.const_mul (t^2)
  have le := comparison (h.weighted t) (grid k) (fun i => (hx i).const_mul t)
    (hy.const_mul t) (hi.const_mul t) st (Fintype.card_fin _) (Fintype.card_fin _)
  have eq (ω : Ω) :
      meanSquare (array (grid k) (fun i ω => t * X i ω) ω) =
        t^2 * (variances X k ω:ℝ) := by
    change _ = t^2 * meanSquare (array (grid k) X ω)
    unfold meanSquare array
    simp only [mul_pow,← mul_sum]
    ring
  have root : √((2^k:ℕ):ℝ) / √((2^(k+k):ℕ):ℝ) = (√((2^k:ℕ):ℝ))⁻¹ := by
    rw [pow_add,Nat.cast_mul,Real.sqrt_mul_self (by positivity),← one_div]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  have p (ω) : product (normalized (array (grid k) (fun i ω => t * X i ω) ω) 1) =
      blockPhase X t k ω := by
    unfold blockPhase
    congr 1
    funext i j
    simp only [normalized,array,one_mul]
  simp only [eq,Fintype.card_fin,root,p] at le
  exact le

theorem block_limit (h : Dyadic P X Y) (hx : ∀ i, Measurable (X i))
    (hy : Measurable Y) (hi : Integrable Y P) (hs : Integrable (fun ω => Y ω ^ 2) P)
    (t : ℝ) :
    Tendsto (fun k => ∫ ω, ‖blockPhase X t k ω -
      (factor t (variances X k ω) : ℂ)‖ ∂P) atTop (𝓝 0) := by
  have st : Integrable (fun ω => (t * Y ω)^2) P := by
    simpa only [mul_pow] using hs.const_mul (t^2)
  have pow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)
  have sr := Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp pow)
  have first := sr.inv_tendsto_atTop.mul_const (∫ ω, |t * Y ω| ∂P)
  rw [zero_mul] at first
  have last := (total_int_limit (hy.const_mul t) st).comp pow
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (compare_scaled h hx hy hi hs t)
    (by simpa only [zero_add] using! first.add last)

theorem factor_integrable (hx : ∀ i, Measurable (X i)) (t : ℝ) (k : ℕ) :
    Integrable (fun ω => factor t (variances X k ω)) P :=
  (integrable_const (1:ℝ)).mono'
    ((factor_continuous t).measurable.comp
      (mean_square_measurable (grid k) hx).subtype_mk).aestronglyMeasurable
    (.of_forall fun _ => factor_bound _ _)

theorem dyadic_limit (h : Dyadic P X Y) (hx : ∀ i, Measurable (X i))
    (hy : Measurable Y) (hi : Integrable Y P) (hs : Integrable (fun ω => Y ω ^ 2) P)
    (t : ℝ) :
    Tendsto (fun k => ‖(∫ ω, phase (t * Y ω) ∂P) -
      ((∫ ω, factor t (variances X k ω) ∂P : ℝ) : ℂ)‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (block_limit h hx hy hi hs t)
  have e := h.row_average (grid k) t (k := k) (Fintype.card_fin _)
  have cast : (∫ ω, (factor t (variances X k ω) : ℂ) ∂P) =
      ((∫ ω, factor t (variances X k ω) ∂P : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun ω => factor t (variances X k ω))
  rw [← e.2,← cast]
  erw [← integral_sub e.1 ((factor_integrable (P := P) hx t k).ofReal (𝕜 := ℂ))]
  exact norm_integral_le_integral_norm _

theorem Dyadic.characteristic (h : Dyadic P X Y) (hx : ∀ i, Measurable (X i))
    (hy : Measurable Y) (hi : Integrable Y P) (hs : Integrable (fun ω => Y ω ^ 2) P) :
    ∃ ρ : ProbabilityMeasure ℝ≥0, ∀ t : ℝ,
      (∫ ω, phase (t * Y ω) ∂P) = ((∫ v, factor t v ∂ρ : ℝ) : ℂ) := by
  obtain ⟨ρ,s,mono,lim⟩ := variance_limit (variances X)
    (fun k => (mean_square_measurable (grid k) hx).subtype_mk)
    (fun k => (h.mean_square (grid k) hs).1)
    (∫ ω, Y ω ^ 2 ∂P) (fun k => (h.mean_square (grid k) hs).2.le)
  refine ⟨ρ,fun t => ?_⟩
  have zero := (dyadic_limit h hx hy hi hs t).comp mono.tendsto_atTop
  have limit := (Complex.continuous_ofReal.tendsto _).comp (lim t)
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (tendsto_nhds_unique (tendsto_const_nhds.sub limit).norm zero))

end HeightGeometry.Mixture
