import SignedSweep
import WindowEnds
import WindowSecants

/-!
# Recovery from the ranks of the images of the step rays

No common frame is assumed. The matrix need only
be onto over the coefficient ring.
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

theorem rank_range (t : ℝ) :
    profile J A p t ∈ Icc 0 (Fintype.card R : ℝ) := by
  let X := (sections J ((-t) +ᵥ p)).map A
  have lo := dim_mono (bot_le : ⊥ ≤ X)
  have hi := dim_mono (le_top : X ≤ ⊤)
  rw [dim_bot] at lo
  rw [dim_top] at hi
  exact ⟨lo,hi⟩

theorem coarea (onto : Function.Surjective A.mulVec) :
    Integrable (centered (Fintype.card R) (profile J A p)) ∧
      (∫ t, centered (Fintype.card R) (profile J A p) t) = J.vol A p := by
  classical
  exact (secants A J p).signed (rank_range A J p)
    (end_positive A J p) (end_negative A J p onto)

theorem volume_eq_of_ranks {J' : GaussianLogVolume O} {q : I → Label}
    (onto : Function.Surjective A.mulVec) (h : ∀ t, profile J A p t = profile J' A q t) :
    J.vol A p = J'.vol A q := by
  rw [← (coarea A J p onto).2,← (coarea A J' q onto).2,funext h]

end HeightGeometry.Windows
