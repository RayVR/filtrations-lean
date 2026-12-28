import RankWindow

/-!
# The rank of a step at every depth

The domain of a cut is a box of step rays. For such
a domain the condition count is linear in the depth.
Its increment is the dimension of the image.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {P : PlaceModule O} (A : Matrix R I O)

theorem twist_conditions (X : P.Sub I) (m s : ℤ) :
    ((P.twist m).app X).conditions A (P.ball (m+s) R) = X.conditions A (P.ball s R) := by
  rw [← twist_ball,Sub.conditions,← Hom.app_mapSup,val_twist,val_twist,Sub.conditions]
  ring

theorem twist_change (X : P.Sub I) (m : ℤ) :
    change P A ((P.twist m).app X) m = change P A X 0 := by
  have e := twist_conditions A X m 0
  rw [add_zero] at e
  rw [change,change,twist_conditions,e,zero_add]

variable (J : GaussianLogVolume O) (p : I → Label)

def sections (J : GaussianLogVolume O) (p : I → Label) :=
  Sub.box fun i => J.step (p i)

def cutRank (J : GaussianLogVolume O) (A : Matrix R I O) (p : I → Label) :=
  dim ((sections J p).map A)

theorem ray_change (m : ℕ) :
    change J.placeModule A ((sections J p).1 (m+1)) m = cutRank J A p := by
  let D := sections J p
  have e : (D.1 (m+1)).conditions A (J.placeModule.ball m R) =
      (D.1 m).conditions A (J.placeModule.ball m R) := by
    rw [← D.2.sup_ball (Nat.le_succ m)]
    simp only [Sub.conditions,sup_ball_mapSup _ _ le_rfl]
  rw [change,e,← Nat.cast_add_one]
  unfold D
  unfold cutRank sections
  rw [GaussianLogVolume.conditions_eq_mul,GaussianLogVolume.conditions_eq_mul]
  push_cast
  ring

end HeightGeometry.Windows
