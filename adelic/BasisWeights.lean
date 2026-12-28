import Mathlib

/-!
# Optimum weight of a basis

A basis is an independent set of column indices that spans
the same subspace as all the columns. Negative weights are
allowed. Each local independent set can be extended inside
any prescribed set of indices that contains it.
-/

noncomputable section
open Set Module

namespace HeightGeometry.Bases
variable {K I : Type} {E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {v : I → E} {s t b : Finset I}

/-- Rank of the columns with indices in s. -/
def size (K : Type) [Field K] [Module K E] (v : I → E) (s : Finset I) : ℕ :=
  finrank K (Submodule.span K (v '' (s : Set I)))

/-- A basis for the whole family. -/
def Full (K : Type) [Field K] [Module K E] (v : I → E) (b : Finset I) : Prop :=
  LinearIndepOn K v b ∧ Submodule.span K (v '' (b : Set I)) = Submodule.span K (range v)

/-- Maximum sum of weights on a basis. -/
def best (K : Type) [Field K] [Module K E] (v : I → E) (x : I → ℝ) : ℝ :=
  sSup ((fun b : Finset I => ∑ i ∈ b, x i) '' {b | Full K v b})

theorem extend (h : LinearIndepOn K v s) (le : s ⊆ t) :
    ∃ c : Finset I, s ⊆ c ∧ c ⊆ t ∧ LinearIndepOn K v c ∧
      Submodule.span K (v '' (c : Set I)) = Submodule.span K (v '' (t : Set I)) := by
  have hst : (s : Set I) ⊆ t := le
  have fin := t.finite_toSet.subset (h.extend_subset hst)
  refine ⟨fin.toFinset,?_,?_,?_,?_⟩
  · intro i hi
    exact fin.mem_toFinset.mpr (h.subset_extend hst hi)
  · intro i hi
    exact h.extend_subset hst (fin.mem_toFinset.mp hi)
  · rw [fin.coe_toFinset]
    exact h.linearIndepOn_extend hst
  rw [fin.coe_toFinset]
  exact h.span_image_extend_eq_span_image hst

theorem choose_subset (K : Type) [Field K] [Module K E] (v : I → E) (t : Finset I) :
    ∃ c : Finset I, c ⊆ t ∧ LinearIndepOn K v c ∧
      Submodule.span K (v '' (c : Set I)) = Submodule.span K (v '' (t : Set I)) := by
  have empty : LinearIndepOn K v ((∅ : Finset I) : Set I) := by
    rw [Finset.coe_empty]
    exact linearIndepOn_empty K v
  obtain ⟨c,_,rest⟩ := extend empty (Finset.empty_subset t)
  exact ⟨c,rest⟩

theorem card (h : LinearIndepOn K v s) : size K v s = s.card := by
  have hh : LinearIndependent K (fun i : ↥s => v i) := h
  have eq := finrank_span_eq_card hh
  have e : range (fun i : ↥s => v i) = v '' (s : Set I) := by ext; simp
  rw [e,Fintype.card_coe] at eq
  exact eq

theorem card_le (h : LinearIndepOn K v s) (le : s ⊆ t) : s.card ≤ size K v t := by
  obtain ⟨c,hc,_,ic,e⟩ := extend h le
  rw [size,← e]
  change _ ≤ size K v c
  rw [card ic]
  exact Finset.card_le_card hc

variable [Fintype I]

omit [Fintype I] in
theorem full_size (h : Full K v b) : b.card = finrank K (Submodule.span K (range v)) := by
  rw [← card h.1,size,h.2]

theorem attained (K : Type) [Field K] [Module K E] (v : I → E) (x : I → ℝ) :
    ∃ b : Finset I, Full K v b ∧ (∑ i ∈ b, x i) = best K v x := by
  obtain ⟨c,_,ic,sc⟩ := choose_subset K v Finset.univ
  rw [Finset.coe_univ,image_univ] at sc
  let F (b : Finset I) := ∑ i ∈ b, x i
  let S := {b : Finset I | Full K v b}
  classical
  have fin : S.Finite := Set.finite_univ.subset (subset_univ _)
  have hne : fin.toFinset.Nonempty := ⟨c,fin.mem_toFinset.mpr ⟨ic,sc⟩⟩
  obtain ⟨b,hb,all⟩ := Finset.exists_max_image fin.toFinset F hne
  have h : Full K v b := fin.mem_toFinset.mp hb
  have e : IsGreatest (F '' S) (F b) := by
    refine ⟨⟨b,h,rfl⟩,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact all a (fin.mem_toFinset.mpr ha)
  exact ⟨b,h,e.csSup_eq.symm⟩

theorem le_best (h : Full K v b) (x : I → ℝ) :
    ∑ i ∈ b, x i ≤ best K v x :=
  le_csSup (((Set.toFinite {b : Finset I | Full K v b}).image _).bddAbove)
    ⟨b,h,rfl⟩

end HeightGeometry.Bases
