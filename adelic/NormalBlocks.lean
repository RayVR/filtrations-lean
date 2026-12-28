import NormalAverage

/-!
# One draw from each block

The product of the block averages is the average over all
transversals. A transversal has one entry in every row, so
it cannot contain a repeated entry from the array of sites.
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


omit [Fintype I] in
theorem small_product (s : Finset I) (x : I → ℂ) (h : ∀ i, ‖x i‖ ≤ 1) :
    ‖∏ i ∈ s, x i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans ih

omit [Fintype I] in
theorem product_difference (s : Finset I) (x y : I → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ ∑ i ∈ s, ‖x i - y i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y i * ∏ j ∈ s, x j) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (small_product s x hx))
      ((mul_le_of_le_one_left (norm_nonneg _) (hy i)).trans ih)

/-- The empirical characteristic function with one draw in each row. -/
def product (f : I → J → ℝ) : ℂ := ∏ i, avgPhase (f i)

theorem product_norm (f : I → J → ℝ) : ‖product f‖ ≤ 1 :=
  small_product univ _ (fun _ => avg_norm _)

theorem transversal [DecidableEq I] (f : I → J → ℝ) :
    product f = (∑ c : I → J, phase (∑ i, f i (c i))) / (N:ℂ)^m := by
  unfold product avgPhase phase
  rw [prod_div_distrib,prod_const,card_univ,Fintype.prod_sum (fun i j => Complex.exp
    (f i j * Complex.I))]
  simp only [Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem block_bound [Nonempty J] (f : I → J → ℝ) :
    ‖product f - (exp (-(∑ i, amount (f i))) : ℂ)‖ ≤
      ∑ i, (|∑ j, f i j| / N + (∑ j, error (f i j)) / N) := by
  rw [← sum_neg_distrib,Real.exp_sum,Complex.ofReal_prod]
  refine (product_difference univ (fun i => avgPhase (f i)) (fun i => exp (-amount (f i)))
    (fun _ => avg_norm _) ?_).trans (sum_le_sum fun i _ => avg_bound (f i))
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (amount_nonneg _)

/-- The mean square of the entire array. -/
def meanSquare (f : I → J → ℝ) : ℝ := ((∑ i, ∑ j, (f i j)^2) / N) / m

theorem meanSquare_nonneg (f : I → J → ℝ) : 0 ≤ meanSquare f := by
  unfold meanSquare
  positivity

def normalized (f : I → J → ℝ) (t : ℝ) (i : I) (j : J) : ℝ := t*f i j / √m

theorem amounts (t : ℝ) (f : I → J → ℝ) :
    (∑ i, amount (normalized f t i)) = t^2/2 * meanSquare f := by
  unfold amount normalized meanSquare
  simp only [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← sum_div,← mul_sum]
  ring

end HeightGeometry.Mixture
