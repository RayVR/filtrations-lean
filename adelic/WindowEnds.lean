import ColumnRules
import WindowPrice
import WindowLimit

/-!
# The ends of the sweep

The image of a product of small balls is the small
ball if the matrix is onto. Add it to the input and
pass to the limit in the image with a fixed target.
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

theorem join_map {M : ValuedModule O} {u : I → M.Sub Unit} {Y : M.Sub R}
    (h : Generates (col A) u Y) (Z : M.Sub R) :
    (Sub.box u).mapSup A Z = Y ⊔ Z := by
  refine eq_of_forall_ge_iff fun C => ?_
  rw [Sub.mapSup_le_iff,Sub.mem_box_hom,sup_le_iff,h C]
  rfl

variable [DecidableEq R]

theorem end_positive :
    Tendsto (fun m : ℕ => excess J A p m) atTop (𝓝 0) := by
  suffices h : ∀ m : ℕ, excess J A p m = (D).conditions A (B (-m) R) from
    (large_ball A J p).congr (fun m => (h m).symm)
  intro m
  simpa using excess_integer A J p (-(m:ℤ))

theorem end_negative (onto : Function.Surjective A.mulVec) :
    Tendsto (fun m : ℕ => excess J A p (-m) - m * (Fintype.card R : ℝ))
      atTop (𝓝 (J.vol A p)) := by
  let Y : J.placeModule.Sub R := atMatrix J.toLogVolume onto p
  have gen : Generates (col A) (fun i => J.lattice (p i)) Y :=
    atMatrix_generates J.toLogVolume onto p
  let X := fun m : ℕ => Sub.box fun i => J.lattice (p i) ⊔ B m Unit
  have h : Tendsto X atTop (𝓝 D) :=
    continuous_box.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i => sup_ball J (p i))
  have cont : Continuous (fun Z : J.placeModule.Sub I => val (Z.mapSup A Y)) := by fun_prop
  have lim := cont.continuousAt.tendsto.comp h
  have id : (D).mapSup A Y = Y := (join_map A gen Y).trans (sup_idem _)
  change Tendsto _ _ (𝓝 (val ((D).mapSup A Y))) at lim
  rw [id,show val Y = J.vol A p from atMatrix_value J.toLogVolume onto p] at lim
  refine lim.congr (fun m => ?_)
  have e := excess_integer A J p (m:ℤ)
  rw [Int.cast_natCast] at e
  rw [e,Sub.conditions,val_ball,Int.cast_natCast,sub_neg_eq_add,add_sub_cancel_right]
  have full : Generates (col A) (fun _ => B m Unit) (B m R) := by
    rw [ball_eq_box (ι := R)]
    exact power (col_span onto) _
  change val ((X m).mapSup A Y) = _
  unfold X domain
  rw [join_map A (gen.sup full),join_map A gen,sup_eq_left.mpr le_sup_left]

end HeightGeometry.Windows
