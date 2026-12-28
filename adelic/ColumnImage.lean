import RowJoins

/-!
# Image of a box under a surjective matrix

A formula with no equations names this image in the
completion. Its value is the original log volume. The
universal property for sums extends from formulas to all
subspaces by density.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set
open HeightGeometry.Joins

namespace HeightGeometry.Columns
variable {O I J R : Type} [CommRing O] [Fintype I] [Fintype J] [Fintype R]
  {M : ValuedModule O}

/-- The subspace spanned by the indicated column images. -/
def Generates (v : I → Matrix R Unit O) (U : I → M.Sub Unit) (B : M.Sub R) : Prop :=
  ∀ D : M.Sub R, B ≤ D ↔ ∀ i, v i ∈ (U i).hom D

variable {T : Type} [Preorder T] [Nonempty T] (W : LogVolume O T)
  {A : Matrix R I O} (onto : Function.Surjective A.mulVec)

/-- A column regarded as a matrix with a single input. -/
def col (A : Matrix R I O) (i : I) : Matrix R Unit O := replicateCol Unit fun r => A r i

include onto in
omit [Fintype R] in
private theorem stacked : Function.Surjective (fromRows (0 : Matrix Empty I O) A).mulVec := by
  refine Sum.forall_fun_iff_forall_elim.mpr fun y z => ?_
  obtain ⟨x,rfl⟩ := onto z
  refine ⟨x,?_⟩
  rw [fromRows_mulVec]
  exact congrArg (fun w => Sum.elim w (A *ᵥ x)) (Subsingleton.elim _ _)

/-- A formula for the image under a surjective matrix. -/
def atMatrix (onto : Function.Surjective A.mulVec) (a : I → T) : W.premodule.completion.Sub R :=
  W.premodule.toSub (PPFormula.mk a 0 A (stacked onto))

theorem atMatrix_value (a : I → T) : val (atMatrix W onto a) = W.vol A a := by
  unfold atMatrix
  rw [Premodule.val_toSub]
  exact W.logVolume_of_isEmpty (PPFormula.mk a 0 A (stacked onto))

theorem atMatrix_join (a : I → T) (D : W.premodule.completion.Sub R) :
    atMatrix W onto a ⊔ D = (Sub.box (W.lattice ∘ a)).mapSup A D := by
  classical
  let w : PPFormula O T R := PPFormula.mk a 0 A (stacked onto)
  rw [← Sub.mapSup_one,show Sub.box (W.lattice ∘ a) =
      W.premodule.toSub (PPFormula.box a) from (W.toSub_box a).symm]
  refine (W.premodule.denseRange_toSub R).induction_on D
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro q
  change (W.premodule.toSub w).mapSup _ _ = _
  rw [← Premodule.toSub_mapSup,← Premodule.toSub_mapSup]
  apply congrArg (W.premodule.toSub (ι := R))
  change w.mapSup 1 q = (PPFormula.box a).mapSup A q
  simp [PPFormula.mapSup,PPFormula.box,w]

theorem atMatrix_generates (a : I → T) :
    Generates (col A) (W.lattice ∘ a) (atMatrix W onto a) := by
  intro D
  have eq : atMatrix W onto a ≤ D ↔ atMatrix W onto a ⊔ D ≤ D :=
    by rw [sup_le_iff,and_iff_left le_rfl]
  rw [eq,atMatrix_join,Sub.mapSup_le_iff,Sub.mem_box_hom]
  exact and_iff_left le_rfl

end HeightGeometry.Columns
