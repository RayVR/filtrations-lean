import Mathlib

/-!
# Nonnegative weights with the same finite measurements

Given more columns than rows, translate two points in a
single fibre into the positive cone and rescale both together.
-/

noncomputable section
open Matrix Module
namespace HeightGeometry.Prices
variable {R T : Type} [Fintype R] [Fintype T]

theorem small_collision (p : Matrix R T ℝ)
    (more : Fintype.card R < Fintype.card T) {b : ℝ} (positive : 0 < b) :
    ∃ u v : T → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
      ∑ i, u i ≤ b ∧ ∑ i, v i ≤ b ∧ p.mulVec u = p.mulVec v ∧ u ≠ v := by
  have bad : ¬ Function.Injective p.mulVecLin := by
    intro h
    have a := LinearMap.finrank_le_finrank_of_injective h
    rw [finrank_pi,finrank_pi] at a
    exact more.not_ge a
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨y,z,e,d⟩ := bad
  let a := fun i => |y i| + |z i|
  let x := a + y
  let w := a + z
  have hx (i : T) : 0 ≤ x i := by
    change 0 ≤ |y i| + |z i| + y i
    linarith only [neg_le_abs (y i),abs_nonneg (z i)]
  have hw (i : T) : 0 ≤ w i := by
    change 0 ≤ |y i| + |z i| + z i
    linarith only [neg_le_abs (z i),abs_nonneg (y i)]
  have u : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  have v : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  let s := (∑ i, x i) + (∑ i, w i) + 1
  let k := b/s
  have l : 0 < s := by unfold s; positivity
  have t : 0 < k := div_pos positive l
  have g : k*s = b := div_mul_cancel₀ b l.ne'
  refine ⟨k • x,k • w,fun i => mul_nonneg t.le (hx i),fun i => mul_nonneg t.le (hw i),
    ?_,?_,?_,?_⟩
  · rw [← g]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by unfold s; linarith only [v]) t.le
  · rw [← g]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by unfold s; linarith only [u]) t.le
  · change p.mulVecLin (k • (a+y)) = p.mulVecLin (k • (a+z))
    rw [map_smul,map_smul,map_add,map_add,e]
  intro eq
  exact d (add_left_cancel (smul_right_injective _ t.ne' eq : a+y = a+z))

end HeightGeometry.Prices
