import StateIntegral
import ReferenceBlocks

/-!
# Recover one side from the integrated shared state

Add two copies of every output coordinate. Choose
their levels independently. The higher level controls
one side and the lower level controls the other.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {P : PlaceModule O} (A : Matrix R I O)
variable (J : GaussianLogVolume O)
local notation "V" => ((Site →₀ ℝ) × ℝ)
variable (g : I → LocalPerm) (x : I → V)

variable [DecidableEq R]

def area (J : GaussianLogVolume O) (A : Matrix R I O)
    (g : I → LocalPerm) (x : I → V) (a b : ℝ) :=
  ∫ t, dim (shared J A.bordered.bordered (twice R (frames g x) a b)
    (twice R (frames g (-x)) (-a) (-b)) t)

theorem area_eq {a b : ℝ} (le : a ≤ b) :
    area J A g x a b = Fintype.card R * (b-a) +
      excess J A (frames g x) b + excess J A (frames g (-x)) (-a) := by
  let G : (I ⊕ R) ⊕ R → LocalPerm := Sum.elim (Sum.elim g (fun _ => 1)) (fun _ => 1)
  let X : (I ⊕ R) ⊕ R → V := Sum.elim (Sum.elim x (fun _ => (0,a))) (fun _ => (0,b))
  have e : frames G X = twice R (frames g x) a b := by
    funext i
    rcases i with (i|i)|i <;> simp [G,X,frames,twice,mark,frame_zero]
  have r : frames G (-X) = twice R (frames g (-x)) (-a) (-b) := by
    funext i
    rcases i with (i|i)|i <;> simp [G,X,frames,twice,mark,frame_zero]
  have w := (opposite_integral A.bordered.bordered J
    A.bordered.bordered_mulVec_surjective G X).2
  rw [e,r,blocks_price,blocks_price,max_eq_right le,max_eq_left (neg_le_neg le)] at w
  unfold area
  rw [w]
  ring

theorem area_change {a b : ℝ} (le : a ≤ b) :
    area J A g x a b - area J A g x a a =
      Fintype.card R * (b-a) - (excess J A (frames g x) a - excess J A (frames g x) b) := by
  rw [area_eq A J g x le,area_eq A J g x le_rfl]
  ring

theorem area_increment {a b : ℝ} (le : a ≤ b) :
    area J A g x a b - area J A g x a a =
      ∫ t in a..b, (Fintype.card R : ℝ) - profile J A (frames g x) t := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (secants A J (frames g x)).anti.intervalIntegrable,intervalIntegral.integral_const,
    smul_eq_mul,coarea_interval _ _ _ le,area_change A J g x le,mul_comm]

end HeightGeometry.Windows
