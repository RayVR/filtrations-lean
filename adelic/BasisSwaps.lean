import BasisThreshold

/-!
# Exchange at the threshold

A basis that contains i has an exchange option of weight
at least the price. To insert i into a basis, keep all
strictly more expensive columns. They do not span i.
-/

noncomputable section
open Set Module

namespace HeightGeometry.Bases
variable {K I : Type} {E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {v : I → E} {s t b : Finset I}
variable [Fintype I]

theorem fill (h : LinearIndepOn K v s) (eq : s.card = finrank K (Submodule.span K (range v))) :
    Full K v s := by
  obtain ⟨c,left,_,hc,sc⟩ := extend h (Finset.subset_univ _)
  rw [Finset.coe_univ,image_univ] at sc
  have f : Full K v c := ⟨hc,sc⟩
  have e := Finset.eq_of_subset_of_card_le left ((full_size f).trans eq.symm).le
  rwa [e]

omit [Fintype I] in
theorem outside {z : E} {T : Set I} {W : Submodule K E}
    (h : z ∈ Submodule.span K (v '' T)) (ne : z ∉ W) :
    ∃ j ∈ T, v j ∉ W := by
  by_contra! all
  apply ne
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨j,hj,rfl⟩
  exact all j hj

variable [DecidableEq I]

theorem exchange (h : Full K v b) (i : I) (hi : i ∈ b) (x : I → ℝ) :
    ∃ j ∉ b.erase i, price K v i x ≤ x j ∧ Full K v (insert j (b.erase i)) := by
  have n : v i ∉ Submodule.span K (v '' (↑(b.erase i) : Set I)) := by
    rw [Finset.coe_erase]
    exact h.1.notMem_span hi
  obtain ⟨j,m,ns⟩ := outside (price_attained K v i x) n
  have nj : j ∉ b.erase i := fun e => ns (Submodule.subset_span ⟨j,e,rfl⟩)
  refine ⟨j,nj,m,fill ?_ ?_⟩
  · rw [Finset.coe_insert]
    exact (h.1.mono (show (↑(b.erase i) : Set I) ⊆ b from Finset.erase_subset ..)).insert ns
  rw [Finset.card_insert_of_notMem nj,Finset.card_erase_add_one hi,full_size h]

theorem replace (h : Full K v b) (i : I) (hi : i ∉ b) (ne : v i ≠ 0) (x : I → ℝ) :
    ∃ j ∈ b, x j ≤ price K v i x ∧ Full K v (insert i (b.erase j)) := by
  let s := b.filter (fun j => price K v i x < x j)
  have sb : s ⊆ b := Finset.filter_subset ..
  have independent : LinearIndepOn K v (↑(insert i s) : Set I) := by
    rw [Finset.coe_insert]
    apply (h.1.mono (show (s : Set I) ⊆ b from sb)).insert
    intro m
    apply price_maximal K v i x ne
    exact Submodule.span_mono (image_mono (fun _ hj => (Finset.mem_filter.mp hj).2)) m
  obtain ⟨c,left,right,ic,sc⟩ := extend independent (Finset.insert_subset_insert i sb)
  have hc : Full K v c := by
    refine ⟨ic,sc.trans (le_antisymm (Submodule.span_mono (image_subset_range v _)) ?_)⟩
    rw [← h.2]
    exact Submodule.span_mono (image_mono (show (b : Set I) ⊆ (↑(insert i b) : Set I)
      from Finset.subset_insert _ _))
  obtain ⟨j,jc,e⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨right,by rw [Finset.card_insert_of_notMem hi,full_size hc,full_size h]⟩
  have ji : j ≠ i := by
    rintro rfl
    exact jc (left (Finset.mem_insert_self ..))
  have jb : j ∈ b := (Finset.mem_insert.mp (e ▸ Finset.mem_insert_self j c)).resolve_left ji
  have low : x j ≤ price K v i x :=
    le_of_not_gt fun high => jc (left (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨jb,high⟩)))
  have eq : c = insert i (b.erase j) := by
    have q := congrArg (fun t : Finset I => t.erase j) e
    simpa [Finset.erase_insert jc,Finset.erase_insert_of_ne (Ne.symm ji)] using q
  exact ⟨j,jb,low,eq ▸ hc⟩

end HeightGeometry.Bases
