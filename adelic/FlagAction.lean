import FlagProfile
import CoefficientFlat

/-!
# Each apartment acts by addition of weights

All choices of a finite field and a dual coordinate system
give maps to the same rank module. The addition law holds
on each apartment. The map of the union requires no choice
of a basis adapted to a pair.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Module RankModule MetricLattice
  RealFiltration CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Flags

variable {k V K : Type} [Field k] [AddCommGroup V] [Module k V] [Field K]
  {S : Finset Site}
  (e : ∀ i : S, Discrete.Symbol i.val ≃ k)
  (α : Pattern S ≃ (V →ₗ[k] k))

variable (G : GaussianModel K) (b : Basis S k V)

def point (F : Flag S k V) : G.M.Filtration := G.filtration (profile e α F)

theorem point_coord (x : S → ℝ) :
    point e α G (flag b x) = changeBasis e α b • G.filtration (ofCoeffs (weights x)) := by
  rw [point,profile_flag,GaussianModel.smul_filtration]

theorem point_add (x y : S → ℝ) :
    point e α G (flag b (x+y)) = point e α G (flag b x) ∔ point e α G (flag b y) := by
  rw [point_coord,point_coord,point_coord,weights_add,G.filtration_ofCoeffs_add,
    group_smul_coneAdd]

theorem point_scale (c : ℝ≥0) (x : S → ℝ) :
    point e α G (flag b (c • x)) = c • point e α G (flag b x) := by
  rw [point_coord,weights_smul,Frame.scale_coeff,point_coord,smul_comm]

theorem point_opposite (x : S → ℝ) :
    IsOpposite (point e α G (flag b x)) (point e α G (flag b (-x))) :=
  isOpposite_map_neg (fun y => point e α G (flag b y)) (point_add e α G b) x

theorem point_distance (x y : S → ℝ) :
    dist (point e α G (flag b x)) (point e α G (flag b y)) =
      ‖point e α G (flag b (x-y))‖ := by
  have eq := point_add e α G b (x-y) y
  rw [sub_add_cancel] at eq
  rw [eq,dist_coneAdd_self]

end HeightGeometry.Flags
