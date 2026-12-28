import CutGreedy

/-!
# A linear form below the integral of the cut function

Use the greedy weights for x. The form is exact at x and
bounds the integral from below at every y.
-/

noncomputable section
open Finset MeasureTheory
namespace HeightGeometry.Cuts
variable {I : Type} [DecidableEq I] {c : Finset I → ℝ}
  (null : c ∅ = 0)
  (sub : ∀ a b, c (a ∪ b) + c (a ∩ b) ≤ c a + c b)
  (x y : I → ℝ)
local notation "up(" S "," x "," t ")" => (Finset.filter (fun i => t < x i) S)

variable [Fintype I] (zero : c univ = 0)
open Bases
local notation "lev(" c "," x ")" => (fun t : ℝ => c up(univ,x,t))
local notation "price(" c "," x ")" => (∫ t : ℝ, c up(univ,x,t))
local notation "at₀(" w "," x ")" => (fun t : ℝ => ∑ i : I, w i * jump (x i) t)
local notation "form(" w "," x ")" => (∑ i : I, w i * x i)

omit [DecidableEq I] in
theorem weighted_law (w : I → ℝ) :
    Integrable at₀(w,x) ∧ (∫ t, at₀(w,x) t) = form(w,x) := by
  have i (j) (_ : j ∈ univ) := (jump_integral (x j)).1.const_mul (w j)
  refine ⟨integrable_finsetSum _ i,?_⟩
  rw [integral_finsetSum _ i]
  simp only [integral_const_mul,fun z => (jump_integral z).2]

omit [DecidableEq I] in
theorem weighted_cut {w : I → ℝ} (total : ∑ i, w i = 0) (t : ℝ) :
    at₀(w,x) t = ∑ i ∈ up(univ,x,t), w i := by
  simp only [jump,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total,zero_mul,sub_zero]
  simp [Finset.sum_filter]

include null sub zero

theorem integrable_cut : Integrable lev(c,x) := by
  obtain ⟨w,_,m,t⟩ := greedy_weights null sub x univ
  exact (weighted_law x w).1.congr (Filter.Eventually.of_forall
    fun u => (weighted_cut x (m.trans zero) u).trans (t u))

theorem support_form :
    ∃ w : I → ℝ, price(c,x) = form(w,x) ∧ ∀ y : I → ℝ, form(w,y) ≤ price(c,y) := by
  obtain ⟨w,l,m,t⟩ := greedy_weights null sub x univ
  refine ⟨w,?_,fun y => ?_⟩
  · rw [← (weighted_law x w).2]
    exact integral_congr_ae (Filter.Eventually.of_forall
      fun u => ((weighted_cut x (m.trans zero) u).trans (t u)).symm)
  rw [← (weighted_law y w).2]
  exact integral_mono (weighted_law y w).1 (integrable_cut null sub y zero)
    (fun u => (weighted_cut y (m.trans zero) u).trans_le (l _ (filter_subset _ _)))

end HeightGeometry.Cuts
