import CopyMinimum

/-!
# The overlap function and its optimizers

The least optimizer at each threshold is invariant. These
optimizers decrease with the threshold. At one half the
optimizer gives a nearest invariant subspace.
-/

noncomputable section
open NumberField RankModule ValuedModule ValuedLattice MetricLattice
  CompleteMetricLattice Filter Topology Discrete Discrete.PartitionProfile
  Gaussian Set
namespace HeightGeometry.Frame
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  {I J : Type} [Fintype I] [Fintype J]
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "Act(" g ")" => (GaussianModel.action G (Symmetry.ofLocalPerm g))
local notation "C(" i ")" => (GaussianModel.action G (Symmetry.copy i))
local notation "apply₀(" f "," X ")" => (ValuedModule.Reduction.app (Hom.toReduction f) X)
local notation "L(" g "," X ")" => apply₀(Act(g),X)
local notation "ι(" i "," X ")" => apply₀(C(i),X)
local notation "W" => (A.M.Sub Unit)
local notation "Vec" => (Site →₀ ℝ)
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration G (ofCoeffs u)) t)

variable (U V : A.M.Sub I)
local notation "overlap(" U "," V ")" => (dim (ι(0,U) ⊓ ι(1,V)))
local notation "dist₀(" U "," V ")" => (dist ι(0,U) ι(1,V))
local notation "net(" U "," V "," t ")" => (overlap(U,V) - t * dim V)

theorem best_overlap (t : ℝ) (pos : 0 ≤ t) :
    ∃ Z : A.M.Sub I, (∀ g : LocalPerm, L(g,Z) = Z) ∧
      (∀ V, net(U,V,t) ≤ net(U,Z,t)) ∧ ∀ V, net(U,Z,t) ≤ net(U,V,t) → Z ≤ V := by
  obtain ⟨Z,h,m,l⟩ := copy_minimum A U (fun V => t * dim V)
    (continuous_const.mul continuous_val)
    (fun V => mul_nonneg pos (val_nonneg V))
    (fun X Y => by
      rw [← mul_add,← mul_add]; exact le_of_eq (congrArg (t * ·) (val_sup_add_val_inf X Y)))
    (fun g X => congrArg _ ((Act(g)).dim_app X))
  refine ⟨Z,h,fun V => ?_,fun V r => l V ?_⟩
  · linarith only [m V]
  linarith only [r]

theorem optimizers_decrease {s t : ℝ} (lt : s < t) {Y Z : A.M.Sub I}
    (y : ∀ V, net(U,V,s) ≤ net(U,Y,s)) (z : ∀ V, net(U,V,t) ≤ net(U,Z,t)) : Z ≤ Y := by
  have e := y (Y ⊔ Z)
  have f := z (Y ⊓ Z)
  have g : dim (Y ⊔ Z) + dim (Y ⊓ Z) = dim Y + dim Z := val_sup_add_val_inf Y Z
  have u : (t - s) * (dim Z - dim (Y ⊓ Z)) ≤ 0 := by
    linarith only [e,f,overlap_super A U Y Z,congrArg (s * ·) g]
  have a := nonpos_of_mul_nonpos_right u (sub_pos.mpr lt)
  exact inf_eq_left.mp (eq_of_le_of_val_le inf_le_left
    (show dim Z ≤ dim (Z ⊓ Y) by rw [inf_comm]; exact sub_nonpos.mp a))

theorem copy_distance :
    dist₀(U,V) = dim U - 2 * net(U,V,(1/2)) := by
  have e : dim (ι(0,U) ⊔ ι(1,V)) + overlap(U,V) = dim U + dim V := by
    exact (val_sup_add_val_inf ι(0,U) ι(1,V)).trans
      (congrArg₂ (· + ·) ((C(0)).dim_app U) ((C(1)).dim_app V))
  rw [MetricLattice.dist_eq]
  change dim _ - dim _ = _
  linarith only [e]

theorem nearest_fixed :
    ∃ Z : A.M.Sub I, (∀ g : LocalPerm, L(g,Z) = Z) ∧
      (∀ V, dist U Z ≤ dist₀(U,V)) ∧ ∀ V, dist₀(U,V) ≤ dist U Z → Z ≤ V := by
  obtain ⟨Z,h,m,l⟩ := best_overlap A U (1/2) (by norm_num)
  have eq : dist U Z = dist₀(U,Z) := by
    rw [← action_dist A C(0) U Z,fixed_copy A h 0,fixed_copy A h 1]
  refine ⟨Z,h,fun V => ?_,fun V r => l V ?_⟩
  · rw [eq,copy_distance,copy_distance]
    linarith only [m V]
  rw [eq,copy_distance,copy_distance] at r
  linarith only [r]

end HeightGeometry.Frame
