import BasisGain

/-!
# Maximum bases and arbitrary thresholds

Fix an optimum basis. Whenever every column on one
side of a cut is strictly heavier than every column
on the other, the basis on the heavy side spans it.
This includes a whole group of tied columns at once.
-/

noncomputable section
open Set Module

namespace HeightGeometry.Bases
variable {K I : Type} {E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {v : I → E} {s t b : Finset I}
variable [Fintype I]
variable {x : I → ℝ} (h : Full K v b) (opt : ∑ j ∈ b, x j = best K v x)

include h opt in
theorem greedy (p : I → Prop) [DecidablePred p]
    (sep : ∀ i, p i → ∀ j, ¬p j → x j < x i) :
    finrank K (Submodule.span K (v '' {j | p j})) = (b.filter p).card := by
  classical
  let d := b.filter p
  have db : (d : Set I) ⊆ b := Finset.filter_subset ..
  have small : LinearIndepOn K v (d : Set I) := h.1.mono db
  have eq : Submodule.span K (v '' {j | p j}) = Submodule.span K (v '' (d : Set I)) := by
    apply le_antisymm _ (Submodule.span_mono (image_mono (show (d : Set I) ⊆ {j | p j}
      from fun j hj => (Finset.mem_filter.mp hj).2)))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_contra n
    have ne : v i ≠ 0 := fun e => n (e.symm ▸ Submodule.zero_mem _)
    have out : i ∉ b := fun hb => n (Submodule.subset_span
      ⟨i,Finset.mem_filter.mpr ⟨hb,hi⟩,rfl⟩)
    let y (j : I) : ℝ := if j ∈ d then 1 else 0
    have lo : price K v i y ≤ 0 := by
      by_contra! pos
      apply n
      refine Submodule.span_mono (image_mono ?_) (price_attained K v i y)
      intro j hj
      by_contra bad
      have m : price K v i y ≤ y j := hj
      exact pos.not_ge (by simpa [y,show j ∉ d from bad] using m)
    obtain ⟨j,hj,le,q⟩ := replace h i out ne y
    have low : ¬p j := by
      intro hp
      have mem : j ∈ d := Finset.mem_filter.mpr ⟨hj,hp⟩
      have z := le.trans lo
      norm_num [y,mem] at z
    have e := le_best q x
    have nf : i ∉ b.erase j := fun a => out (Finset.mem_erase.mp a).2
    rw [Finset.sum_insert nf,← opt,← Finset.add_sum_erase b x hj] at e
    exact (sep i hi j low).not_ge (le_of_add_le_add_right e)
  rw [eq]
  exact card small

end HeightGeometry.Bases
