import RankDomination
import SeparatedPairs
import CopyCorrelation

/-!
# A column test in a disjoint copy

Assume that each pair of subspaces in disjoint copies
has overlap at most the product of dimensions, in one
coordinate. This also bounds the part of any finite power
that lies in a column condition. Every step attains the bound.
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

local notation "overlap(" U "," V ")" => (dim (ι(0,U) ⊓ ι(1,V)))
local notation "area(" U "," V ")" => (dim (ι(1,V) ⊓ ValuedModule.Sub.pow ι(0,U) _))
local notation "gen(" U ")" => (IsDefinableFrom (GaussianModel.steps G) U)
variable (V : A.M.Sub J)
  (bound : ∀ U X : A.M.Sub Unit,
    dim ((A.action (Symmetry.copy 0)).app U ⊓ (A.action (Symmetry.copy 1)).app X) ≤ dim U * dim X)

theorem area_stable (U : W) (g : LocalPerm) :
    area(L(g,U),V) = area(U,V) := by
  obtain ⟨k,r⟩ := separate_actions A ![g,1]
  have e := (Act(k)).dim_app (ι(1,V) ⊓ ι(0,U).pow J)
  rw [Hom.app_inf,Reduction.app_pow,r,r] at e
  simpa using! e

theorem area_step (P : W)
    (u : ∀ X : W, area(X,V) ≤ dim X * dim V) (z : P ∈ A.steps) :
    area(P,V) = dim P * dim V := by
  obtain ⟨D,d,c,t,b,s,l⟩ := minimal_flat A
  obtain ⟨⟨w,r⟩,rfl⟩ := z
  obtain ⟨g,ξ,rfl⟩ := w.exists_eq
  obtain ⟨Q,q,e⟩ := complementary A d c s l t b (s ξ r)
  have a := (split_iff (copy_compl A 0 e).inf_eq_bot ι(1,V)).mpr
    (cross_split A d c s l (s ξ r) q e V)
  rw [(C(1)).dim_app] at a
  have h : dim st(ξ,r) + dim Q = 1 := by
    rw [← show dim (st(ξ,r) ⊔ Q) + dim (st(ξ,r) ⊓ Q) = dim st(ξ,r) + dim Q from
      val_sup_add_val_inf _ _,e.inf_eq_bot,e.sup_eq_top,dim_bot]
    simp
  have k : L(g,st(ξ,r)) = (A.filtration (g • ofCoeffs ξ)).step r :=
    congrArg (fun z : A.M.Filtration => z.step r)
      (A.filtration_smul (Symmetry.ofLocalPerm g) (ofCoeffs ξ)).symm
  change area(((A.filtration (g • ofCoeffs ξ)).step r),V) = dim ((A.filtration (g • ofCoeffs ξ)).step r) * dim V
  rw [← k,area_stable,(Act(g)).dim_app]
  exact le_antisymm (u _) (by
    have j := congrArg (· * dim V) h
    rw [add_mul,one_mul] at j
    linarith only [a,j,u Q])

include bound in
theorem area_bound (U : W) : area(U,V) ≤ dim U * dim V := by
  rw [mul_comm]
  apply power_bound (M := A.M)
    (fun {I} _ X => dim (ι(1,X) ⊓ ι(0,U).pow I)) _ _ (dim U) _ V
  · intro I K _ _ X p Y
    rw [Hom.app_mapSup,Hom.app_infComap]
    exact part_modular _ _ _ _
  · intro I _
    rw [Reduction.app_bot,bot_inf_eq,dim_bot]
  intro X
  rw [Sub.pow_unit,inf_comm,mul_comm]
  exact bound U X

theorem copy_product_bound
    (erg : ∀ Z : W, (∀ g : LocalPerm, L(g,Z) = Z) → dim Z = 0 ∨ dim Z = 1)
    (U X : W) : overlap(U,X) ≤ dim U * dim X := by
  obtain ⟨Z,z,h⟩ := covariance_bound A U X
  rcases erg Z z with k|k <;> rw [k] at h <;> linarith only [h]

end HeightGeometry.Frame
