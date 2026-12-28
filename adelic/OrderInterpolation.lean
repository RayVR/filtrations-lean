import OverlapCurve

/-!
# Inclusions between disjoint copies

At threshold zero, the least optimizer is the least
invariant subspace above the original subspace.
It lies below every witness to the inclusion.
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

local notation "corr(" U "," V ")" => (overlap(U,V) - dim U * dim V)
local notation "spread(" X ")" => (dim X * (1 - dim X))
local notation "gen(" X ")" => (IsDefinableFrom (GaussianModel.steps G) X)


theorem invariant_hull :
    ∃ Z : A.M.Sub I, (∀ g : LocalPerm, L(g,Z) = Z) ∧ U ≤ Z ∧
      ∀ V, ι(0,U) ≤ ι(1,V) ↔ Z ≤ V := by
  obtain ⟨Z,z,h,k⟩ := best_overlap A U 0 le_rfl
  have r := h ⊤
  rw [Reduction.app_top,inf_top_eq,zero_mul,zero_mul,sub_zero,sub_zero,
    (C(0)).dim_app,fixed_overlap A U z] at r
  have l := inf_eq_left.mp (eq_of_le_of_val_le inf_le_left r)
  refine ⟨Z,z,l,fun V => ⟨fun w => k V ?_,fun w => ?_⟩⟩
  · rw [inf_eq_left.mpr w,zero_mul,zero_mul,sub_zero,sub_zero]
    exact dim_mono inf_le_left
  have a : ι(0,U) ≤ ι(0,Z) :=
    inf_eq_left.mp (by rw [← Hom.app_inf,inf_eq_left.mpr l])
  have b : ι(1,Z) ≤ ι(1,V) :=
    inf_eq_left.mp (by rw [← Hom.app_inf,inf_eq_left.mpr w])
  rw [fixed_copy A z] at a b
  exact a.trans b

theorem order_interpolation :
    ι(0,U) ≤ ι(1,V) ↔ ∃ Z : A.M.Sub I, (∀ g : LocalPerm, L(g,Z) = Z) ∧ U ≤ Z ∧ Z ≤ V := by
  obtain ⟨Z,z,l,h⟩ := invariant_hull A U
  refine ⟨fun w => ⟨Z,z,l,(h V).mp w⟩,?_⟩
  rintro ⟨Y,y,p,q⟩
  have k : ι(0,U) ≤ ι(1,Y) := by
    rw [fixed_copy A y 1,← fixed_copy A y 0]
    exact inf_eq_left.mp (by rw [← Hom.app_inf,inf_eq_left.mpr p])
  exact (h V).mpr (((h Y).mp k).trans q)

end HeightGeometry.Frame
