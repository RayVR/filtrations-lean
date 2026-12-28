import NormalCosts

/-!
# A comparison of characteristic functions

The error for the sum of one entry in each of M blocks
of size N is at most the square root of M/N times the first
absolute moment, plus the integrated Taylor error.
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


theorem mean_square_measurable (hx : ∀ i, Measurable (X i)) :
    Measurable (fun ω => meanSquare mat(ω)) := by
  unfold meanSquare array
  fun_prop

theorem exp_integrable {f : Ω → ℝ} (hf : Measurable f) (le : ∀ ω, f ω ≤ 0) :
    Integrable (fun ω => exp (f ω)) P := by
  refine (integrable_const (1:ℝ)).mono' hf.exp.aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact le ω

include h in
theorem comparison [Nonempty I] [Nonempty J] (hx : ∀ i, Measurable (X i))
    (hy : Measurable Y) (hi : Integrable Y P) (hs : Integrable (fun ω => Y ω ^ 2) P)
    {a b : ℕ} (m_eq : m = 2^a) (n_eq : N = 2^b) :
    (∫ ω, ‖product ys(ω) - (exp (-(meanSquare mat(ω) / 2)) : ℂ)‖ ∂P) ≤
      √m / √N * (∫ ω, |Y ω| ∂P) + ∫ ω, totalError m (Y ω) ∂P := by
  have mp : (0:ℝ) < m := by positivity
  have np : (0:ℝ) < N := by positivity
  have main := h.row_average e 1 m_eq
  simp only [one_mul] at main
  have ih : Integrable (fun ω => exp (-(meanSquare mat(ω) / 2))) P :=
    exp_integrable ((mean_square_measurable e hx).div_const _).neg
      (fun ω => neg_nonpos.mpr (div_nonneg (meanSquare_nonneg _) zero_le_two))
  let C (i : I) (ω : Ω) := |∑ j, ys(ω) i j| / N + (∑ j, error (ys(ω) i j)) / N
  have left (i) := first_cost h e hi i n_eq
  have right (i) := second_cost h e hy hs i
  have int (i) : Integrable (C i) P := (left i).1.add (right i).1
  have eq (i) : (∫ ω, C i ω ∂P) = √N / √m / N * (∫ ω, |Y ω| ∂P) +
      ∫ ω, error (Y ω / √m) ∂P := by
    unfold C
    rw [integral_add (left i).1 (right i).1,(left i).2,(right i).2]
  refine (integral_mono (main.1.sub (ih.ofReal (𝕜 := ℂ))).norm
    (integrable_finsetSum univ (fun i _ => int i)) (fun ω => ?_)).trans ?_
  · have le := block_bound ys(ω)
    rw [amounts,one_pow,one_div,inv_mul_eq_div] at le
    exact le
  rw [integral_finsetSum _ (fun i _ => int i)]
  simp_rw [eq]
  unfold totalError
  rw [sum_const,card_univ,nsmul_eq_mul,mul_add,integral_const_mul]
  apply le_of_eq
  congr 1
  field_simp
  rw [Real.sq_sqrt mp.le,Real.sq_sqrt np.le]

end HeightGeometry.Mixture
