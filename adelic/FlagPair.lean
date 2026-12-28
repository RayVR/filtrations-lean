import Mathlib

/-!
# A common basis for two finite flags

Choose a nonzero vector in the first nonzero part of the
first flag. A functional which separates it from the last
part of the second flag that excludes it gives a hyperplane.
Both flags split along this line and hyperplane. Repeat in
the hyperplane.
-/

noncomputable section
open Set Module

namespace HeightGeometry.Flags
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  {A B : Set (Submodule k V)}
  (fa : A.Finite) (ca : IsChain (· ≤ ·) A) (ta : ⊤ ∈ A)
  (fb : B.Finite) (cb : IsChain (· ≤ ·) B) (bb : ⊥ ∈ B)
include fa ca ta fb cb bb

theorem split_line (D : Submodule k V) (ne : D ≠ ⊥) :
    ∃ (v : V) (f : V →ₗ[k] k), v ∈ D ∧ f v ≠ 0 ∧
      ∀ L ∈ A ∪ B, ∀ x ∈ D, x ∈ L → v ∈ L ∨ f x = 0 := by
  let S := {L ∈ A | D ⊓ L ≠ ⊥}
  have s : S.Nonempty := ⟨⊤,ta,by rwa [inf_top_eq]⟩
  obtain ⟨P,⟨pa,np⟩,small⟩ := (fa.subset (show S ⊆ A from fun _ h => h.1)).exists_minimal s
  obtain ⟨v,⟨vd,vp⟩,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot np
  let T := {L ∈ B | v ∉ L}
  have t : T.Nonempty := ⟨⊥,bb,by simpa using nz⟩
  obtain ⟨Q,⟨qb,nq⟩,large⟩ := (fb.subset (show T ⊆ B from fun _ h => h.1)).exists_maximal t
  obtain ⟨f,nf,kill⟩ := Submodule.exists_le_ker_of_notMem nq
  refine ⟨v,f,vd,nf,?_⟩
  rintro L (la|lb) x xd xl
  · by_cases e : D ⊓ L = ⊥
    · have z : x ∈ D ⊓ L := ⟨xd,xl⟩
      rw [e,Submodule.mem_bot] at z
      exact Or.inr (by rw [z,map_zero])
    have le : P ≤ L := (ca.total pa la).elim id (small ⟨la,e⟩)
    exact .inl (le vp)
  by_cases vl : v ∈ L
  · exact .inl vl
  have le : L ≤ Q := (cb.total lb qb).elim id (large ⟨lb,vl⟩)
  exact .inr (kill (le xl))

variable [FiniteDimensional k V]

theorem adapted (D : Submodule k V) :
    ∃ s : Set V, s ⊆ D ∧ LinearIndepOn k id s ∧
      ∀ L ∈ A ∪ B, ∀ x ∈ D, x ∈ L → x ∈ Submodule.span k (s ∩ L) := by
  induction D using WellFoundedLT.induction with
  | ind D ih =>
    by_cases z : D = ⊥
    · refine ⟨∅,empty_subset _,linearIndepOn_empty _ _,fun L _ x hx _ => ?_⟩
      rw [z,Submodule.mem_bot] at hx
      rw [hx]
      exact Submodule.zero_mem _
    obtain ⟨v,f,vd,nf,split⟩ := split_line fa ca ta fb cb bb D z
    have lt : D ⊓ f.ker < D := by
      refine lt_iff_le_not_ge.mpr ⟨inf_le_left,fun le => nf ?_⟩
      exact (le vd).2
    obtain ⟨s,sub,ind,old⟩ := ih _ lt
    have out : v ∉ Submodule.span k s := fun mem =>
      nf (show v ∈ f.ker from ((show Submodule.span k s ≤ D ⊓ f.ker from
        Submodule.span_le.mpr sub) mem).2)
    refine ⟨insert v s,insert_subset vd (fun x hx => (sub hx).1),ind.id_insert out,?_⟩
    intro L hL x xd xl
    let a := f x / f v
    let D' := Submodule.span k (insert v s ∩ (L : Set V))
    have ax : a • v ∈ D' ∧ a • v ∈ L := by
      rcases split L hL x xd xl with vl|hx
      · exact ⟨D'.smul_mem a (Submodule.subset_span ⟨mem_insert _ _,vl⟩),L.smul_mem a vl⟩
      simp [a,hx]
    have diff : x-a • v ∈ D ⊓ f.ker := by
      refine ⟨D.sub_mem xd (D.smul_mem a vd),?_⟩
      change f (x - a • v) = 0
      unfold a
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nf,sub_self]
    have rem := old L hL _ diff (L.sub_mem xl ax.2)
    have le : Submodule.span k (s ∩ (L : Set V)) ≤ D' :=
      Submodule.span_mono (Set.inter_subset_inter (subset_insert _ _) (subset_refl _))
    have sum := D'.add_mem (le rem) ax.1
    rwa [sub_add_cancel] at sum

theorem basis_pair {I : Type} (b₀ : Basis I k V) :
    ∃ b : Basis I k V, ∀ L ∈ A ∪ B, Submodule.span k (b '' {i | b i ∈ L}) = L := by
  obtain ⟨s,_,ind,gen⟩ := adapted fa ca ta fb cb bb ⊤
  have range : Set.range (id ∘ (Subtype.val : s → V)) = s := by
    simp
  have sp : ⊤ ≤ Submodule.span k (Set.range (id ∘ (Subtype.val : s → V))) := by
    rw [range]
    intro x hx
    exact Submodule.span_mono inter_subset_left (gen ⊤ (Or.inl ta) x hx hx)
  let b := Basis.mk ind sp
  let e := b.indexEquiv b₀
  refine ⟨b.reindex e,fun L hL => le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact hi
  intro x hx
  refine Submodule.span_mono ?_ (gen L hL x Submodule.mem_top hx)
  rintro y ⟨ys,yl⟩
  have eq : b.reindex e (e ⟨y,ys⟩) = y := by simp [Basis.reindex_apply,b]
  exact ⟨_,show b.reindex e (e ⟨y,ys⟩) ∈ L by rwa [eq],eq⟩

end HeightGeometry.Flags
