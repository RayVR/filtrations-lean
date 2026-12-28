import Mathlib

/-!
# Power sums with separated coefficients

Use positive integral coefficients that increase by a
factor greater than twice the number of coordinates.
Among the coordinates of maximal size, the last one
dominates all the others, even if their phases vary.
-/

noncomputable section
open Filter Topology Function Real

namespace HeightGeometry.Powers
variable {ι : Type} [Fintype ι]

def order (i : ι) : ℕ := (Fintype.equivFin ι i).val

def weight (i : ι) : ℕ := (2 * Fintype.card ι + 1) ^ order i

theorem weight_pos (i : ι) : 0 < weight i := by unfold weight; positivity

theorem separated (i j : ι) (le : order j ≤ order i) (ne : j ≠ i) :
    (2 * (Fintype.card ι : ℝ)) * weight j ≤ weight i := by
  have lt : order j < order i := lt_of_le_of_ne le fun eq =>
    ne ((Fintype.equivFin ι).injective (Fin.ext eq))
  have h : 2 * Fintype.card ι * weight j ≤ weight i := by
    let d := 2 * Fintype.card ι + 1
    change 2 * Fintype.card ι * d ^ order j ≤ d ^ order i
    refine (Nat.mul_le_mul_right _ (show 2 * Fintype.card ι ≤ d by unfold d; omega)).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by unfold d; omega) lt
  exact_mod_cast h

variable [Nonempty ι]

theorem last_largest (x : ι → ℝ) :
    ∃ i, x i = (⨆ j, x j) ∧ ∀ j, x i = x j → order j ≤ order i := by
  classical
  obtain ⟨k,_,maximal⟩ := Finset.univ.exists_max_image x Finset.univ_nonempty
  let S := Finset.univ.filter fun i => x i = x k
  obtain ⟨i,hi,hi'⟩ := S.exists_max_image order ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have top : x i = x k := (Finset.mem_filter.mp hi).2
  refine ⟨i,le_antisymm (Finite.le_ciSup x i) (ciSup_le fun j => ?_),fun j eq => ?_⟩
  · exact (maximal j (Finset.mem_univ _)).trans_eq top.symm
  exact hi' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm.trans top⟩)

omit [Nonempty ι] in
theorem dominates (x : ι → ℝ) (nn : ∀ i, 0 ≤ x i) (i : ι) (pos : 0 < x i)
    (maximal : ∀ j, x j ≤ x i) (last : ∀ j, x i = x j → order j ≤ order i) :
    ∀ᶠ n : ℕ in atTop, ∀ j, j ≠ i →
      2 * (Fintype.card ι : ℝ) * (weight j * x j ^ n) ≤ weight i * x i ^ n := by
  apply eventually_all.mpr
  intro j
  rcases (maximal j).eq_or_lt with eq|lt
  · exact .of_forall fun n ne => by
      rw [eq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (separated _ _ (last j eq.symm) ne) (pow_nonneg pos.le _)
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (nn j) pos.le) ((div_lt_one pos).mpr lt)
  have lim := decay.const_mul (2*(Fintype.card ι:ℝ)*weight j)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (show 0 < (weight i : ℝ) from
    Nat.cast_pos.mpr (weight_pos i)))] with n hn
  intro _
  change 2*(Fintype.card ι:ℝ)*weight j * (x j / x i)^n < _ at hn
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos pos _)] at hn
  rw [← mul_assoc]
  exact hn.le

end HeightGeometry.Powers
