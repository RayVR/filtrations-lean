import DyadicSums

/-!
# The expectation of the two errors

One error is the absolute mean of a row. Its expectation
uses only the law of that row sum. The second error uses
only the law of one entry.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
  {u v : ℝ}

variable {I J : Type} [Fintype I] [Fintype J]
local notation "N" => (Fintype.card J)
local notation "m" => (Fintype.card I)

variable (h : Dyadic P X Y) (e : I × J ↪ ℕ)
local notation "mat(" ω ")" => array e X (ω)
local notation "ys(" ω ")" => normalized (array e X (ω)) 1


include h in
omit [IsProbabilityMeasure P] in
theorem Dyadic.mean_square [Nonempty I] [Nonempty J]
    (hi : Integrable (fun ω => Y ω ^ 2) P) :
    Integrable (fun ω => meanSquare mat(ω)) P ∧
    (∫ ω, meanSquare mat(ω) ∂P) = ∫ ω, Y ω ^ 2 ∂P := by
  have sq (i : I) (j : J) : Integrable (fun ω => (mat(ω) i j)^2) P :=
    (h.single _).sq.integrable_iff.mpr hi
  have line (i : I) : Integrable (fun ω => ∑ j, (mat(ω) i j)^2) P :=
    integrable_finsetSum _ fun j _ => sq i j
  have eq (i : I) (j : J) : (∫ ω, (mat(ω) i j)^2 ∂P) = ∫ ω, Y ω ^ 2 ∂P :=
    (h.single _).sq.integral_eq
  unfold meanSquare
  refine ⟨((integrable_finsetSum _ fun i _ => line i).div_const _).div_const _,?_⟩
  rw [integral_div,integral_div,integral_finsetSum _ (fun i _ => line i)]
  simp_rw [integral_finsetSum _ (fun j _ => sq _ j),eq,sum_const,card_univ,nsmul_eq_mul]
  have mp : (m:ℝ) ≠ 0 := by positivity
  have np : (N:ℝ) ≠ 0 := by positivity
  field_simp

include h in
omit [IsProbabilityMeasure P] in
theorem first_cost (hy : Integrable Y P) (i : I) {k : ℕ} (n : N = 2^k) :
    Integrable (fun ω => |∑ j, ys(ω) i j| / N) P ∧
    (∫ ω, |∑ j, ys(ω) i j| / N ∂P) =
      (√N / √m / N) * ∫ ω, |Y ω| ∂P := by
  have same := h.sum (fun j => e (i,j)) (fun _ _ eq => (Prod.mk.inj (e.injective eq)).2) n
  have cmp := same.comp (u := fun r : ℝ => |r| / √m / N) (by fun_prop)
  have eq : (fun ω => |∑ j, ys(ω) i j| / N) =
      (fun r : ℝ => |r| / √m / N) ∘ fun ω => ∑ j, X (e (i,j)) ω := by
    ext ω
    simp only [Function.comp_apply,normalized,array,one_mul,← sum_div,abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have factor : (fun r : ℝ => |r| / √m / N) ∘ (fun ω => √N * Y ω) =
      fun ω => √N / √m / N * |Y ω| := by
    ext ω
    simp only [Function.comp_apply,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  rw [eq]
  refine ⟨cmp.integrable_iff.mpr ?_,cmp.integral_eq.trans ?_⟩
  · rw [factor]
    exact hy.abs.const_mul _
  rw [factor,integral_const_mul]

include h in
omit [IsProbabilityMeasure P] in
theorem second_cost [Nonempty J] (hY : Measurable Y)
    (hi : Integrable (fun ω => Y ω ^ 2) P) (i : I) :
    Integrable (fun ω => (∑ j, error (ys(ω) i j)) / N) P ∧
    (∫ ω, (∑ j, error (ys(ω) i j)) / N ∂P) = ∫ ω, error (Y ω / √m) ∂P := by
  have bd : Integrable (fun ω => error (Y ω / √m)) P := by
    refine ((hi.div_const ((√m)^2)).const_mul 4).mono'
      (error_continuous.measurable.comp (hY.div_const _)).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (error_nonneg _),div_pow]
      using (show ‖error (Y ω / √m)‖ ≤ 4*(Y ω / √m)^2 by
        rw [Real.norm_eq_abs,abs_of_nonneg (error_nonneg _)]
        exact error_bound _)
  have same (j : J) : IdentDistrib (fun ω => error (ys(ω) i j))
      (fun ω => error (Y ω / √m)) P P := by
    simp only [normalized,array,one_mul]
    exact (h.single (e (i,j))).comp (error_continuous.measurable.comp (measurable_id.div_const _))
  have int (j) := (same j).integrable_iff.mpr bd
  refine ⟨(integrable_finsetSum _ (fun j _ => int j)).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (fun j _ => int j)]
  simp_rw [(same _).integral_eq]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

end HeightGeometry.Mixture
