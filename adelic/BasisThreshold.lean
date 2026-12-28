import BasisWeights

/-!
# The price of a column direction

The price is the greatest input level at which the
columns of at least that weight span the direction.
A zero column will be handled separately.
-/

noncomputable section
open Set Module

namespace HeightGeometry.Bases
variable {K I : Type} {E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {v : I → E} {s t b : Finset I}
variable [Fintype I]

def eligible (K : Type) [Field K] [Module K E] (v : I → E) (i : I) (x : I → ℝ) : Set I :=
  {j | v i ∈ Submodule.span K (v '' {k | x j ≤ x k})}

def price (K : Type) [Field K] [Module K E] (v : I → E) (i : I) (x : I → ℝ) :=
  sSup (x '' eligible K v i x)

variable (K v) (i : I) (x : I → ℝ)

omit [Fintype I] in
theorem eligible_self : i ∈ eligible K v i x :=
  Submodule.subset_span ⟨i,show x i ≤ x i from le_rfl,rfl⟩

theorem weight_le : x i ≤ price K v i x :=
  le_csSup ((Set.toFinite _).image x).bddAbove ⟨i,eligible_self K v i x,rfl⟩

theorem price_attained :
    v i ∈ Submodule.span K (v '' {j | price K v i x ≤ x j}) := by
  let s := (eligible K v i x).toFinite
  have ne : s.toFinset.Nonempty := ⟨i,s.mem_toFinset.mpr (eligible_self K v i x)⟩
  obtain ⟨j,hj,hi⟩ := Finset.exists_max_image s.toFinset x ne
  have jmem := s.mem_toFinset.mp hj
  have maximum : IsGreatest (x '' eligible K v i x) (x j) := by
    refine ⟨⟨_,jmem,rfl⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact hi k (s.mem_toFinset.mpr hk)
  rw [price,maximum.csSup_eq]
  exact jmem

theorem level_le {r : ℝ} (h : v i ∈ Submodule.span K (v '' {j | r ≤ x j}))
    (ne : v i ≠ 0) : r ≤ price K v i x := by
  classical
  let s := Finset.univ.filter (fun j => r ≤ x j)
  have hs : s.Nonempty := by
    by_contra bad
    have e : {j | r ≤ x j} = ∅ := by
      ext j
      exact iff_of_false (fun a => bad ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩)
        (Set.notMem_empty _)
    simp only [e,image_empty,Submodule.span_empty,Submodule.mem_bot] at h
    exact ne h
  obtain ⟨k,hk,lo⟩ := Finset.exists_min_image s x hs
  have a : k ∈ eligible K v i x := by
    apply Submodule.span_mono _ h
    apply image_mono
    exact fun j hj => lo j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  exact (Finset.mem_filter.mp hk).2.trans
    (le_csSup ((Set.toFinite _).image x).bddAbove ⟨k,a,rfl⟩)

theorem price_maximal (ne : v i ≠ 0) :
    v i ∉ Submodule.span K (v '' {j | price K v i x < x j}) := by
  classical
  intro h
  let s := Finset.univ.filter (fun j => price K v i x < x j)
  by_cases hs : s.Nonempty
  · obtain ⟨k,hk,lo⟩ := Finset.exists_min_image s x hs
    apply (Finset.mem_filter.mp hk).2.not_ge
    apply level_le K v i x _ ne
    apply Submodule.span_mono _ h
    apply image_mono
    exact fun j hj => lo j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have e : {j | price K v i x < x j} = ∅ := by
    ext j
    exact iff_of_false (fun a => hs ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩)
      (Set.notMem_empty _)
  simp only [e,image_empty,Submodule.span_empty,Submodule.mem_bot] at h
  exact ne h

end HeightGeometry.Bases
