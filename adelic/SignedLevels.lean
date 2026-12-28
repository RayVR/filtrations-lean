import Mathlib

/-!
# A signed count of levels

Subtract the count above zero with the same threshold.
The resulting function has compact support. Its integral
pays the coordinate with its sign.
-/

noncomputable section
open Set MeasureTheory
namespace HeightGeometry.Bases

def jump (x t : ℝ) : ℝ := (if t < x then 1 else 0) - (if t < 0 then 1 else 0)

theorem jump_intervals (x : ℝ) :
    jump x = (Ico 0 x).indicator 1 - (Ico x 0).indicator 1 := by
  funext t
  simp only [jump,Pi.sub_apply,indicator,mem_Ico,Pi.one_apply]
  rcases lt_or_ge t x with a|a <;> rcases lt_or_ge t 0 with b|b <;>
    split_ifs <;> first | linarith | grind

theorem jump_integral (x : ℝ) :
    Integrable (jump x) ∧ (∫ t, jump x t) = x := by
  have int (a b : ℝ) : Integrable ((Ico a b).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (by simp) (by simp)).integrable_indicator measurableSet_Ico
  rw [jump_intervals]
  refine ⟨(int _ _).sub (int _ _),?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub (int _ _) (int _ _),integral_indicator_one measurableSet_Ico,
    integral_indicator_one measurableSet_Ico,Real.volume_real_Ico,Real.volume_real_Ico]
  cases le_total x 0 with
  | inl h => rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
  | inr h => rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring

variable {I : Type} (x : I → ℝ) (b : Finset I)

def levelSum (x : I → ℝ) (b : Finset I) (t : ℝ) := ∑ i ∈ b, jump (x i) t

theorem levels_integral :
    Integrable (levelSum x b) ∧ (∫ t, levelSum x b t) = ∑ i ∈ b, x i := by
  have int (i : I) (_ : i ∈ b) := (jump_integral (x i)).1
  refine ⟨integrable_finsetSum b int,?_⟩
  unfold levelSum
  rw [integral_finsetSum b int]
  exact Finset.sum_congr rfl fun i _ => (jump_integral _).2

theorem above (t : ℝ) :
    levelSum x b t = ((b.filter (fun i => t < x i)).card : ℝ) -
      b.card * (if t < 0 then (1:ℝ) else 0) := by
  rw [levelSum]
  simp only [jump,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_boole]

theorem below (t : ℝ) :
    levelSum x b t = b.card * (if 0 ≤ t then (1:ℝ) else 0) -
      ((b.filter (fun i => x i ≤ t)).card : ℝ) := by
  have eq (a : ℝ) : jump a t = (if 0 ≤ t then 1 else 0) - (if a ≤ t then 1 else 0) := by
    unfold jump
    split_ifs <;> linarith
  simp only [levelSum,eq,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_boole]

end HeightGeometry.Bases
