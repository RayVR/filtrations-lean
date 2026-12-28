import WindowRay
import WindowStep

/-!
# The rank bounds for one unit of depth

Each column can have its own frame. The upper
bound first restricts the input to a large ball.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {P : PlaceModule O} (A : Matrix R I O)
variable (J : GaussianLogVolume O) (p : I → Label)

def domain (J : ConvexLogVolume O) (p : I → Label) :=
  Sub.box fun i => J.lattice (p i)

def restricted (J : ConvexLogVolume O) (p : I → Label) (m : ℕ) :=
  Sub.box fun i => J.lattice (p i) ⊓ J.placeModule.ball (-m) Unit

theorem parts (m : ℕ) :
    (sections J p).1 m = Sub.box fun i => J.stepLattice (p i) m :=
  (isLax_ray (P := J.placeModule) m).map_box (fun i => J.step (p i))

theorem unit_lower :
    cutRank J A p ≤ change J.placeModule A (domain J.toConvexLogVolume p) 0 := by
  let D := domain J.toConvexLogVolume p
  let P := J.placeModule
  have lo : (sections J p).1 1 ≤ layer 0 1 D := by
    unfold D domain
    rw [parts,(isLax_layer 0 1).map_box]
    exact Sub.box_mono fun i => above_step J.toConvexLogVolume (p i) 1
  have u : layer 0 1 D ≤ D ⊔ P.ball 1 I := by
    rw [layer_eq]
    simp
    exact inf_le_right
  have w := monotone A (lo.trans u) 0
  have e : change P A (D ⊔ P.ball 1 I) 0 = change P A D 0 := by
    simp only [change,Sub.conditions,zero_add,sup_ball_mapSup _ _ le_rfl,
      sup_ball_mapSup _ _ (ball_antitone (by decide : (0:ℤ) ≤ 1))]
  rw [← ray_change A J p 0,Nat.cast_zero]
  exact w.trans_eq e

theorem unit_upper_restricted (m : ℕ) :
    change J.placeModule A (restricted J.toConvexLogVolume p m) 0 ≤
      cutRank J A ((1:ℝ) +ᵥ p) := by
  rw [← ray_change A J _ m,← twist_change A _ m]
  apply monotone
  unfold restricted
  rw [(J.placeModule.twist m).toReduction.isLax.map_box,parts]
  apply Sub.box_mono
  intro i
  rw [Hom.app_inf,twist_ball,add_neg_cancel,inf_comm]
  have e := below_step J.toConvexLogVolume (((1:ℝ) +ᵥ p) i) (m+1)
  rw [J.twist_lattice] at e
  rw [J.twist_lattice]
  have w : ((((1:ℝ) +ᵥ p) i).2 - (↑(↑(m+1:ℕ) : ℤ) : ℝ)) =
      (p i).2 - (↑(↑m:ℤ):ℝ) := by
    change ((1:ℝ) +ᵥ p i).2 - _ = _
    rw [Label.vadd_def]
    dsimp
    push_cast
    ring
  rw [w] at e
  exact e

end HeightGeometry.Windows
