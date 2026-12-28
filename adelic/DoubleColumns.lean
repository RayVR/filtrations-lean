import MatrixFrame
import SupportOrder

/-!
# Fold two copies of the columns together

The image of a doubled matrix on one family equals the
image on the joins of corresponding factors.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set
open HeightGeometry.Joins

namespace HeightGeometry.Columns
variable {O I J R : Type} [CommRing O] [Fintype I] [Fintype J] [Fintype R]
  {M : ValuedModule O}

omit [Fintype I] in
theorem Generates.fold {A : Matrix R I O} {F : I ⊕ I → M.Sub Unit} {D : M.Sub R}
    (h : Generates (col (A.fromCols A)) F D) :
    Generates (col A) (fun i => F (.inl i) ⊔ F (.inr i)) D := by
  intro B
  rw [h B,col_double]
  simp only [Sum.forall,Sum.elim_inl,Sum.elim_inr,hom_sup,forall_and]

end HeightGeometry.Columns
