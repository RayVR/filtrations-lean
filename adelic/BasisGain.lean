import BasisSwaps

/-!
# Change of the maximum basis weight

Raise one weight. For a nonzero column, the gain is
the positive part above the old price. A zero column
does not occur in any basis.
-/

noncomputable section
open Set Module

namespace HeightGeometry.Bases
variable {K I : Type} {E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {v : I → E} {s t b : Finset I}
variable [Fintype I] {i : I} {x y : I → ℝ}
    (off : ∀ j, j ≠ i → y j = x j)

include off

omit [Fintype I] in
theorem unchanged (h : i ∉ b) : ∑ j ∈ b, y j = ∑ j ∈ b, x j :=
  Finset.sum_congr rfl fun j hj => off j fun e => h (e ▸ hj)

theorem ignored (z : v i = 0) : best K v y = best K v x := by
  have eq (c : Finset I) (h : Full K v c) := unchanged off (b := c)
    (fun hi => h.1.ne_zero hi z)
  obtain ⟨c,hc,ec⟩ := attained K v x
  obtain ⟨d,hd,ed⟩ := attained K v y
  apply le_antisymm
  · rw [← ed,eq d hd]
    exact le_best hd x
  rw [← ec,← eq c hc]
  exact le_best hc y

theorem upper_gain :
    best K v y ≤ best K v x + max 0 (y i - price K v i x) := by
  classical
  obtain ⟨c,hc,ec⟩ := attained K v y
  rw [← ec]
  by_cases hi : i ∈ c
  · obtain ⟨j,nj,hj,hb⟩ := exchange hc i hi x
    have le := le_best hb x
    rw [Finset.sum_insert nj] at le
    rw [← Finset.add_sum_erase c y hi,unchanged off (Finset.notMem_erase _ _)]
    linarith only [le,hj,le_max_right 0 (y i - price K v i x)]
  rw [unchanged off hi]
  exact (le_best hc x).trans (le_add_of_nonneg_right (le_max_left _ _))

theorem gain (ne : v i ≠ 0) (inc : x i ≤ y i) :
    best K v y = best K v x + max 0 (y i - price K v i x) := by
  classical
  refine le_antisymm (upper_gain off) ?_
  obtain ⟨c,hc,ec⟩ := attained K v x
  rw [← ec,add_max,add_zero]
  apply max_le
  · apply le_trans _ (le_best hc y)
    apply Finset.sum_le_sum
    intro j _
    by_cases ji : j = i
    · exact ji.symm ▸ inc
    exact (off j ji).ge
  by_cases hi : i ∈ c
  · have le := le_best hc y
    rw [← Finset.add_sum_erase c y hi,unchanged off (Finset.notMem_erase _ _)] at le
    rw [← Finset.add_sum_erase c x hi]
    linarith only [le,weight_le K v i x]
  obtain ⟨j,hj,hx,hb⟩ := replace hc i hi ne x
  have le := le_best hb y
  have n : i ∉ c.erase j := fun e => hi (Finset.mem_erase.mp e).2
  rw [Finset.sum_insert n,unchanged off n] at le
  rw [← Finset.add_sum_erase c x hj]
  linarith only [le,hx]

end HeightGeometry.Bases
