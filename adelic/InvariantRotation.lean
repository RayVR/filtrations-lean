import RemoteProfiles
import FullCopies

/-!
# Rotations preserve the locus of invariant subspaces

A finite diagram can move beyond the support of a local
permutation. Its rotation then stays fixed. The move does
not change the distance to an invariant subspace.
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

open scoped NNReal
local notation "Rot(" c ")" => (GaussianModel.action G (Symmetry.rotation c))
local notation "R(" c "," X ")" => apply₀(Rot(c),X)
variable (c : UnitPair)
variable (g : LocalPerm) (N : ℕ)
local notation "early" => (Set.ofPred (fun n : Site => Prod.snd n < 2*N))
local notation "shift" => (Function.Embedding.mk (fun i : ℕ => i + N) (fun _ _ h => Nat.add_right_cancel h))
local notation "off" => ((range (relabelSite shift))ᶜ)
local notation "back(" ω ")" => ((Subtype.val g⁻¹) ω)

variable (unchanged : ∀ (a : Fin 2) (ω : SampleSpace),
  relabel (Function.Embedding.mk (fun i : ℕ => i + N) (fun _ _ h => Nat.add_right_cancel h))
    (restrictCopy a ((Subtype.val g⁻¹) ω)) =
  relabel (Function.Embedding.mk (fun i : ℕ => i + N) (fun _ _ h => Nat.add_right_cancel h))
    (restrictCopy a ω))
  (kept : ∀ ω ω' : SampleSpace,
    sitePartition {n : Site | n.2 < 2*N} ((Subtype.val g⁻¹) ω) ((Subtype.val g⁻¹) ω') ↔
    sitePartition {n : Site | n.2 < 2*N} ω ω')
local notation "moved(" D ")" => (relabelOn shift D)

include unchanged kept in
theorem remote_diagram {Y : A.M.Sub I} (e : IsDefinableFrom A.steps Y) :
    ∀ᶠ D in atTop, L(g,R(c,L(moved(D),Y))) = R(c,L(moved(D),Y)) := by
  induction e with
  | of_mem h =>
    obtain ⟨⟨x,t⟩,rfl⟩ := h
    filter_upwards [remote_rotation g N unchanged kept c x] with D d
    have k (σ : Symmetry) (u : PartitionProfile) :
        (A.action σ).app ((A.filtration u).step t) = (A.filtration (σ • u)).step t :=
      congrArg (fun z : A.M.Filtration => z.step t) (A.filtration_smul σ u).symm
    rw [k,k,k]
    exact congrArg (fun y => (A.filtration y).step t) d
  | bot => exact Eventually.of_forall fun _ => by simp
  | top => exact Eventually.of_forall fun _ => by simp
  | mapSup _ p _ a b =>
    filter_upwards [a,b] with D u v
    rw [Hom.app_mapSup,Hom.app_mapSup,Hom.app_mapSup,u,v]
  | infComap _ p _ a b =>
    filter_upwards [a,b] with D u v
    rw [Hom.app_infComap,Hom.app_infComap,Hom.app_infComap,u,v]

theorem rotation_preserves {X : A.M.Sub I} (fix : ∀ g : LocalPerm, L(g,X) = X) :
    L(g,R(c,X)) = R(c,X) := by
  obtain ⟨n,h,r⟩ := outside_support g
  have closed : IsClosed {Y : A.M.Sub I | dist L(g,R(c,X)) R(c,X) ≤ 2 * dist Y X} :=
    isClosed_le continuous_const (by fun_prop)
  have le : dist L(g,R(c,X)) R(c,X) ≤ 2 * dist X X := by
    refine closure_minimal ?_ closed (A.dense I X)
    intro Y y
    obtain ⟨D,k⟩ := (remote_diagram A c g n h r y).exists
    let l := relabelOn (Function.Embedding.mk (fun i : ℕ => i + n)
      (fun _ _ h => Nat.add_right_cancel h)) D
    have a : dist R(c,L(l,Y)) R(c,X) = dist Y X := by
      rw [action_dist,← fix l,action_dist,fix l]
    have b : dist L(g,R(c,X)) R(c,L(l,Y)) = dist Y X := by
      calc
        _ = dist L(g,R(c,X)) L(g,R(c,L(l,Y))) := congrArg _ k.symm
        _ = dist Y X := by rw [action_dist,dist_comm,a]
    exact (dist_triangle _ R(c,L(l,Y)) _).trans (by rw [a,b,two_mul])
  rw [dist_self,mul_zero] at le
  exact dist_eq_zero.mp (le_antisymm le dist_nonneg)

end HeightGeometry.Frame
