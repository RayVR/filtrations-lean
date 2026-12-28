import NativeRanks
import NormalHinge

/-!
# A sufficient amount of the original normal law

For variance twelve the lower test exceeds four times the
required bound. A quarter share of this variance suffices.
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
open Real

def dropAt (u : ℝ) := max (1+u) 0 - max (1+u) (-5)

theorem drop_nonneg (u : ℝ) : 0 ≤ dropAt u :=
  sub_nonneg.mpr (max_le_max le_rfl (by norm_num))

theorem drop_integral :
    Integrable dropAt γ ∧ (∫ u, dropAt u ∂γ) = normalMax q 1 0 - normalMax q 1 (-5) := by
  have i (v : ℝ) : Integrable (fun u => max (1+u) v) γ := by
    simpa only [one_mul] using max_int q 1 v 1
  exact ⟨(i 0).sub (i (-5)),integral_sub (i 0) (i (-5))⟩

theorem gap_nonneg (v : ℝ≥0) : 0 ≤ gap v :=
  (integral_nonneg drop_nonneg).trans_eq (drop_integral (v*12)).2

theorem drop_abs (u : ℝ) :
    max (0+u) 0 + max (0+ -u) 0 ≤ dropAt u + dropAt (-u) + (1 + u^2/24) := by
  have b (x : ℝ) (p : 0 ≤ x) :
      max (0+x) 0 + max (0+ -x) 0 ≤ dropAt x + dropAt (-x) + (1 + x^2/24) := by
    rw [zero_add,zero_add,max_eq_left p,max_eq_right (neg_nonpos.mpr p),add_zero]
    have h := drop_nonneg x
    unfold dropAt at *
    by_cases s : -5 ≤ 1 + -x
    · rw [max_eq_left s]
      linarith [le_max_right (1 + -x) 0,sq_nonneg x]
    rw [max_eq_right (not_le.mp s).le]
    nlinarith [le_max_right (1 + -x) 0,sq_nonneg (x-12)]
  rcases le_total 0 u with p|p
  · exact b u p
  simpa only [neg_neg,neg_sq,add_comm] using b (-u) (neg_nonneg.mpr p)

theorem reflect (f : ℝ → ℝ) (m : Measurable f) :
    (∫ u, f (-u) ∂γ) = ∫ u, f u ∂γ := by
  rw [← integral_map (φ := fun u => -u) (f := f) (by fun_prop)
    m.aestronglyMeasurable,gaussianReal_map_neg,neg_zero]

theorem reflected_int (f : ℝ → ℝ) (m : Measurable f) (i : Integrable f γ) :
    Integrable (fun u => f (-u)) γ :=
  (integrable_map_measure m.aestronglyMeasurable
    (show AEMeasurable (fun u : ℝ => -u) γ by fun_prop)).mp
      (by rw [gaussianReal_map_neg,neg_zero]; exact i)

theorem gap_estimate :
    normalMax q 0 0 + normalMax q 0 0 ≤
      (normalMax q 1 0 - normalMax q 1 (-5)) +
      (normalMax q 1 0 - normalMax q 1 (-5)) + (1 + (q:ℝ)/24) := by
  let f (u : ℝ) := max (0+u) 0
  have m : Measurable f := by unfold f; fun_prop
  have i : Integrable f γ := by simpa only [one_mul] using max_int q 0 0 1
  have n : Measurable dropAt := by unfold dropAt; fun_prop
  have j := (drop_integral q).1
  have k := Frame.gaussian_square (q := q)
  have c : Integrable (fun x : ℝ => 1+x^2/24) γ :=
    (integrable_const _).add (k.1.div_const _)
  have fi := reflected_int q f m i
  have gj := reflected_int q dropAt n j
  have e := integral_mono (i.add fi) ((j.add gj).add c) drop_abs
  simp only [Pi.add_apply] at e
  rw [integral_add i fi,integral_add (f := fun u => dropAt u + dropAt (-u)) (j.add gj) c,integral_add j gj,reflect q f m,
    reflect q dropAt n,(drop_integral q).2,integral_add (integrable_const _) (k.1.div_const 24),
    integral_const,probReal_univ,one_smul,integral_div,k.2] at e
  exact e

theorem gap_one : 4 * Real.exp (-5) ≤ gap 1 := by
  have bound : Real.exp (-5) ≤ 1/9 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (5:ℝ) = 5/2 + 5/2 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp (5/2)]
  have sq : 6/5 ≤ Real.sqrt ((12:ℝ)/(2*Real.pi)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity),le_div_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  have e := gap_estimate 12
  rw [Lines.normal_hinge] at e
  norm_num at e sq
  rw [gap,one_mul]
  linarith

end HeightGeometry.Scales
