import ActionConvergence

/-!
# The invariant subspaces for the full symmetry monoid

An invariant subspace for the local permutations is fixed
by every rotation. This holds in every finite power, even
outside the coefficient frame. To prove it, compare a copy
with a rotation after a common sequence of embeddings.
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

local notation "act(" σ "," X ")" => apply₀((GaussianModel.action G σ),X)
local notation "f(" x ")" => (GaussianModel.filtration G x)
local notation "gap(" k "," l "," X ")" =>
  (dist act(k,X) act(l,X))
local notation "gen(" X ")" => (IsDefinableFrom (GaussianModel.steps G) X)
variable (k l : ℕ → Symmetry)
  (near : ∀ x : PartitionProfile, Tendsto (fun n =>
    dist (A.filtration (k n • x)) (A.filtration (l n • x))) atTop (𝓝 0))

theorem image_invariant {X : A.M.Sub I} (h : ∀ g : LocalPerm, L(g,X) = X) (σ : Symmetry) :
    ∀ g : LocalPerm, L(g,act(σ,X)) = act(σ,X) := by
  induction σ using Symmetry.induction_on generalizing X with
  | renamed u =>
    rw [h u]
    exact h
  | rotated b => exact fun g => rotation_preserves A b g h
  | mul σ τ a b =>
    rw [map_mul,Hom.mul_app]
    exact a (b h)

theorem shift_actions :
    ∃ σ : ℕ → Symmetry, ∀ {I : Type} [Fintype I] (X : A.M.Sub I),
      Tendsto (fun n => gap((Symmetry.copy 0 * σ n),(σ n * Symmetry.rotation c),X))
        atTop (𝓝 0) := by
  obtain ⟨σ,e⟩ := shift_limit G c
  exact ⟨σ,fun {_} _ X => close_actions A _ _ e X⟩

theorem rotation_fixed {X : A.M.Sub I} (h : ∀ g : LocalPerm, L(g,X) = X) : R(c,X) = X := by
  obtain ⟨σ,e⟩ := shift_actions A c
  have a (n : ℕ) : gap((Symmetry.copy 0 * σ n),(σ n * Symmetry.rotation c),X) =
      dist X R(c,X) := by
    rw [map_mul,map_mul,Hom.mul_app,Hom.mul_app,
      fixed_copy A (image_invariant A h (σ n)),action_dist]
  have b := e X
  simp_rw [a] at b
  exact (dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds b)).symm

theorem full_invariance (X : A.M.Sub I) :
    (∀ g : LocalPerm, L(g,X) = X) ↔ ∀ σ : Symmetry, act(σ,X) = X := by
  refine ⟨fun h σ => ?_,fun h g => h (Symmetry.ofLocalPerm g)⟩
  induction σ using Symmetry.induction_on with
  | renamed u => exact h u
  | rotated c => exact rotation_fixed A c h
  | mul σ τ u v => rw [map_mul,Hom.mul_app,v,u]

end HeightGeometry.Frame
