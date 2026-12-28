import ColumnRules

/-!
# Variation in products

A change in one factor changes the value of the product by
exactly the change in that factor. The same formula for all
factors gives the change on a power.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set
open HeightGeometry.Joins

namespace HeightGeometry.Columns
variable {O I J R : Type} [CommRing O] [Fintype I] [Fintype J] [Fintype R]
  {M : ValuedModule O}
variable {v : I → Matrix R Unit O} {U V : I → M.Sub Unit} {B C : M.Sub R}


section
variable [DecidableEq I]

theorem generates_box (U : I → M.Sub Unit) :
    Generates (col (1 : Matrix I I O)) U (Sub.box U) := by
  intro D
  rw [← Sub.one_mem_hom_iff_le,Sub.mem_box_hom]
  rfl

omit [Fintype I] in
theorem insert_column (h : Generates v U B) (i : I) (D : M.Sub Unit) :
    Generates v (Function.update U i (U i ⊔ D)) (D.mapSup (v i) B) := by
  intro Y
  rw [Sub.mapSup_le_iff,h Y]
  constructor
  · rintro ⟨a,b⟩ j
    by_cases e : j = i
    · subst j
      rw [Function.update_self,hom_sup]
      exact ⟨b i,a⟩
    rw [Function.update_of_ne e]
    exact b j
  intro h'
  have j := h' i
  rw [Function.update_self,hom_sup] at j
  refine ⟨j.2,fun k => ?_⟩
  by_cases e : k = i
  · exact e.symm ▸ j.1
  simpa [e] using h' k

theorem one_factor (U : I → M.Sub Unit) (i : I) (D : M.Sub Unit) :
    val (Sub.box (Function.update U i (U i ⊔ D))) + val (U i) =
      val (Sub.box U)+val (U i ⊔ D) := by
  let a := col (1 : Matrix I I O) i
  let b : Matrix Unit I O := replicateRow Unit fun j => (1 : Matrix I I O) i j
  have left : b * a = 1 := by
    ext
    simp [a,Matrix.mul_apply,b,col,Matrix.one_apply]
  have proj : b ∈ (Sub.box U).hom (U i) := by
    rw [Sub.mem_box_hom]
    intro j
    change (replicateCol Unit (fun r => b r j)) ∈ (U j).hom (U i)
    by_cases e : j = i
    · subst j
      rw [show replicateCol Unit (fun r => b r i) = 1 by ext; simp [b]]
      exact Sub.one_mem_hom_iff_le.mpr le_rfl
    rw [show replicateCol Unit (fun r => b r j) = 0 by ext; simp [b,Matrix.one_apply,Ne.symm e]]
    exact Submodule.zero_mem _
  have fst : D.infComap a (Sub.box U) = D ⊓ U i := by
    apply le_antisymm
    · refine le_inf (Sub.infComap_le_left ..) ?_
      apply Sub.one_mem_hom_iff_le.mp
      have k := M.mul_mem proj (Sub.mem_hom_infComap D a (Sub.box U))
      rwa [left] at k
    exact Sub.le_infComap_iff.mpr ⟨inf_le_left,Sub.hom_mono inf_le_right le_rfl
      ((generates_box U).member i)⟩
  have snd : D.mapSup a (Sub.box U) = Sub.box (Function.update U i (U i ⊔ D)) :=
    (insert_column (generates_box U) i D).unique (generates_box _)
  have eq := val_mapSup_add_val_infComap D a (Sub.box U)
  rw [fst,snd] at eq
  linarith only [eq,val_sup_add_val_inf D (U i),congrArg val (sup_comm D (U i))]

theorem replace_factor (U : I → M.Sub Unit) (i : I) (D : M.Sub Unit) :
    val (Sub.box (Function.update U i D)) - val (Sub.box U) = val D - val (U i) := by
  have a := one_factor U i D
  have b := one_factor (Function.update U i D) i (U i)
  rw [Function.update_self,Function.update_idem,sup_comm D] at b
  linarith only [a,b]

end

theorem power_change (R : Type) [Fintype R] (A B : M.Sub Unit) :
    val (B.pow R) - val (A.pow R) = Fintype.card R * (val B-val A) := by
  classical
  let f (s : Finset R) (i : R) := if i ∈ s then B else A
  have aux (s : Finset R) :
      val (Sub.box (f s)) - val (A.pow R) = s.card * (val B-val A) := by
    induction s using Finset.induction_on with
    | empty => simp [f,Sub.pow]
    | @insert i s hi ih =>
      have eq : f (insert i s) = Function.update (f s) i B := by
        funext j
        by_cases e : j = i <;> simp [f,e]
      rw [eq,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      have d := replace_factor (f s) i B
      rw [show f s i = A by simp [f,hi]] at d
      linarith only [ih,d]
  simpa [f,Sub.pow] using aux Finset.univ

end HeightGeometry.Columns
