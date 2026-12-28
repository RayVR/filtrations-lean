import New.Model.Gaussian.Model.Steps

/-!
# One additional layer of conditions

Write the increment as a difference of two conditions.
It increases with the domain. The depth of the window
can change if the domain shifts with it.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {P : PlaceModule O} (A : Matrix R I O)

def change (P : PlaceModule O) (A : Matrix R I O) (X : P.Sub I) (m : ℤ) : ℝ :=
  X.conditions A (P.ball (m+1) R) - X.conditions A (P.ball m R)

theorem map_sup (X : P.Sub I) {U V : P.Sub R} (le : U ≤ V) :
    X.mapSup A U ⊔ V = X.mapSup A V := by
  apply le_antisymm
  · exact sup_le (Sub.mapSup_mono le_rfl le) (Sub.mapSup_le_iff.mp le_rfl).2
  exact Sub.mapSup_le_iff.mpr ⟨Sub.hom_mono le_rfl le_sup_left
    (Sub.mapSup_le_iff.mp le_rfl).1,le_sup_right⟩

theorem monotone {X Y : P.Sub I} (le : X ≤ Y) (m : ℤ) :
    change P A X m ≤ change P A Y m := by
  let U := P.ball (m+1) R
  let V := P.ball m R
  have h : U ≤ V := ball_antitone (by omega : m ≤ m+1)
  have w : val (X.mapSup A U ⊓ V) ≤ val (Y.mapSup A U ⊓ V) :=
    val_mono (inf_le_inf_right _ (Sub.mapSup_mono le le_rfl))
  have q (Z : P.Sub I) := val_sup_add_val_inf (Z.mapSup A U) V
  simp only [map_sup A _ h] at q
  unfold change Sub.conditions
  unfold U V at q w
  linarith only [q X,q Y,w]

theorem continuous_change (P : PlaceModule O) (m : ℤ) :
    Continuous (fun X => change P A X m) := by
  unfold change Sub.conditions
  fun_prop

end HeightGeometry.Windows
