import ColumnImage

/-!
# Sums of column images

The universal property of the image gives the effect of
a coordinatewise join. When the columns span the target,
a constant list gives a power.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set
open HeightGeometry.Joins

namespace HeightGeometry.Columns
variable {O I J R : Type} [CommRing O] [Fintype I] [Fintype J] [Fintype R]
  {M : ValuedModule O}
variable {v : I → Matrix R Unit O} {U V : I → M.Sub Unit} {B C : M.Sub R}


omit [Fintype R] in
theorem col_span {A : Matrix R I O} (onto : A.mulVec.Surjective) :
    Submodule.span O (range (col A)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x,hx⟩ := onto (fun r => y r ())
  have eq : y = ∑ i, x i • col A i := by
    ext r j
    change y r () = _
    rw [← congrFun hx r]
    simp [col,Matrix.sum_apply,mulVec,dotProduct,mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))

omit [Fintype I] in
theorem power (span : Submodule.span O (range v) = ⊤) (D : M.Sub Unit) :
    Generates v (fun _ => D) (D.pow R) := by
  intro C
  have every (a : Matrix R Unit O) : a ∈ D.hom (D.pow R) := by
    simpa only [Sub.pow_unit] using Sub.mem_pow_hom_pow a D
  constructor
  · intro le i
    exact Sub.hom_mono le_rfl le (every _)
  intro all
  have cov : Submodule.span O (range v) ≤ D.hom C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact all i
  rw [span] at cov
  classical
  apply Sub.one_mem_hom_iff_le.mp
  exact Sub.mem_box_hom.mpr (fun _ => cov Submodule.mem_top)

omit [Fintype I] in
theorem hom_sup (x : Matrix R Unit O) (A A' : M.Sub Unit) (D : M.Sub R) :
    x ∈ (A ⊔ A').hom D ↔ x ∈ A.hom D ∧ x ∈ A'.hom D := by
  rw [← Sub.mapSup_one]
  exact M.mem_mapSup.trans (by rw [Matrix.mul_one])

namespace Generates
omit [Fintype I]

theorem member (h : Generates v U B) (i : I) : v i ∈ (U i).hom B := (h B).mp le_rfl i

theorem mono (h : Generates v U B) (k : Generates v V C) (le : ∀ i, U i ≤ V i) :
    B ≤ C := (h C).mpr fun i => Sub.hom_mono (le i) le_rfl (k.member i)

theorem unique (h : Generates v U B) (k : Generates v U C) : B = C :=
  le_antisymm (h.mono k fun _ => le_rfl) (k.mono h fun _ => le_rfl)

theorem sup (h : Generates v U B) (k : Generates v V C) :
    Generates v (fun i => U i ⊔ V i) (B ⊔ C) := by
  intro D
  simp only [sup_le_iff,h D,k D,hom_sup,forall_and]

omit [Fintype J] in
theorem column_sum {w : J → Matrix R Unit O} {F : J → M.Sub Unit}
    (h : Generates v U B) (k : Generates w F C) :
    Generates (Sum.elim v w) (Sum.elim U F) (B ⊔ C) := by
  intro D
  simp only [sup_le_iff,h D,k D,Sum.forall,Sum.elim_inl,Sum.elim_inr]

end Generates
end HeightGeometry.Columns
