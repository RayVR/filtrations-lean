import WindowBounds

/-!
# Log volume above a scalar threshold

Append the identity matrix at height zero.
A translation of the original columns sets the threshold.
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

variable [DecidableEq R]

def price (J : GaussianLogVolume O) (A : Matrix R I O) (p : I → Label) :=
  J.vol A.bordered (Sum.elim p (fun _ => (0,0)))

def excess (J : GaussianLogVolume O) (A : Matrix R I O) (p : I → Label) (t : ℝ) :=
  price J A ((-t) +ᵥ p)

theorem price_homogeneous {c : ℝ≥0} (pos : 0 < c) :
    price J A (c • p) = (c:ℝ)*price J A p := by
  unfold price
  rw [← J.homogeneous A.bordered_mulVec_surjective c pos]
  congr 1
  funext i
  cases i with
  | inl => rfl
  | inr => change (0:Label) = c • (0:Label)
           rw [smul_zero]

theorem excess_eq (t : ℝ) :
    excess J A p t =
      J.vol A.bordered (Sum.elim p (fun _ => (0,t))) - Fintype.card R * t := by
  have e := J.raise A.bordered_mulVec_surjective (Sum.elim p (fun _ => (0,t))) (-t)
  rw [mul_neg,← sub_eq_add_neg] at e
  rw [← e]
  unfold excess price
  congr 1
  funext i
  cases i with
  | inl => rfl
  | inr => exact Prod.ext rfl (add_neg_cancel _).symm

theorem excess_integer (s : ℤ) :
    excess J A p (-s) = (D).conditions A (B s R) := by
  rw [excess_eq,Sub.conditions,val_ball,ball_eq_box (ι := R),J.ball_eq_lattice,mul_neg,
    mul_comm (Fintype.card R : ℝ)]
  rw [← J.val_bordered]
  rfl

theorem change_price :
    change J.placeModule A D 0 = price J A ((1:ℝ) +ᵥ p) - price J A p := by
  rw [change,zero_add,← excess_integer,← excess_integer]
  simp [excess]

omit [DecidableEq R] in
theorem rank_smul {c : ℝ≥0} (pos : 0 < c) :
    cutRank J A (c • p) = cutRank J A p := by
  have h : sections J (c • p) = sections J p := by
    unfold sections
    apply congrArg Sub.box
    funext i
    exact Subtype.ext (J.stepLattice_smul pos.ne' (p i))
  rw [cutRank,cutRank,h]

end HeightGeometry.Windows
