import WindowEnds

/-!
# Two reference copies of the identity matrix

In a sum of lattices, only the higher copy counts.
Reflection exchanges the lower and higher copies.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {P : PlaceModule O} (A : Matrix R I O)
variable (J : GaussianLogVolume O) (p : I → Label)
local notation "B" => J.placeModule.ball
local notation "D" => domain J.toConvexLogVolume p

open HeightGeometry.Columns
variable [DecidableEq R]

def mark (R : Type) (p : I → Label) (b : ℝ) : I ⊕ R → Label :=
  Sum.elim p fun _ => (0,b)

def twice (R : Type) (p : I → Label) (a b : ℝ) := mark R (mark R p a) b

theorem test_mark (b : ℝ) (Y : J.premodule.completion.Sub R) :
    atMatrix J.toLogVolume A.bordered_mulVec_surjective (mark R p b) ≤ Y ↔
      (∀ i, Columns.col A i ∈ (J.lattice (p i)).hom Y) ∧
      ∀ j, Columns.col (1 : Matrix R R O) j ∈ (J.lattice (0,b)).hom Y := by
  have h := atMatrix_generates J.toLogVolume A.bordered_mulVec_surjective (mark R p b) Y
  exact h.trans Sum.forall

theorem drop_lower (a b : ℝ) :
    J.vol A.bordered.bordered (twice R p a b) = J.vol A.bordered (mark R p (max a b)) := by
  rw [← atMatrix_value J.toLogVolume A.bordered.bordered_mulVec_surjective,
    ← atMatrix_value J.toLogVolume A.bordered_mulVec_surjective]
  apply congrArg val
  refine eq_of_forall_ge_iff fun Y => ?_
  unfold twice
  rw [test_mark,test_mark,Sum.forall]
  let E := fun c : ℝ => ∀ j, Columns.col (1 : Matrix R R O) j ∈ (J.lattice (0,c)).hom Y
  have lower : Antitone E := fun _ _ le h j => Sub.hom_mono (J.lattice_mono _ le) le_rfl (h j)
  change ((_ ∧ E a) ∧ E b) ↔ _ ∧ E (max a b)
  rw [and_assoc]
  refine and_congr_right fun _ => ⟨fun v => ?_,fun h =>
    ⟨lower (le_max_left ..) h,lower (le_max_right ..) h⟩⟩
  rcases le_total a b with le|le
  · rw [max_eq_right le]
    exact v.2
  rw [max_eq_left le]
  exact v.1

theorem blocks_price (a b : ℝ) :
    J.vol A.bordered.bordered (twice R p a b) =
      excess J A p (max a b) + Fintype.card R * (max a b) := by
  rw [drop_lower,excess_eq,sub_add_cancel]
  rfl

end HeightGeometry.Windows
