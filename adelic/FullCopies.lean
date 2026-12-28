import CopyAction

/-!
# The intersection of the two full copies

Subspaces on any finite power that can be obtained from
either copy are the subspaces fixed by every local permutation.
This includes subspaces outside the coefficient frame.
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

variable {D : Sublattice (A.M.Sub Unit)} (d : D.IsDistributive)
  (closed : IsClosed (D : Set (A.M.Sub Unit)))
  (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
  (least : ∀ T : Sublattice (A.M.Sub Unit), IsClosed (T : Set (A.M.Sub Unit)) →
    (∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn T) → D ≤ T)
local notation "part(" U "," X ")" => (U ⊓ ValuedModule.Sub.pow X _)

theorem copy_intersection (U V : A.M.Sub I) :
    ι(0,U) = ι(1,V) ↔ U = V ∧ ∀ g : LocalPerm, L(g,U) = U := by
  refine ⟨fun e => ?_,?_⟩
  · have h (g : LocalPerm) : L(g,U) = U := by
      obtain ⟨k,p⟩ := separate_actions A ![g,1]
      apply action_inj A C(0)
      change ι(0,L((![g,(1:LocalPerm)] 0),U)) = ι(0,U)
      rw [← p 0,e,p 1]
      simp
    have q (g : LocalPerm) : L(g,V) = V := by
      obtain ⟨k,p⟩ := separate_actions A ![1,g]
      apply action_inj A C(1)
      change ι(1,L((![(1:LocalPerm),g] 1),V)) = ι(1,V)
      rw [← p 1,← e,p 0]
      simp
    rw [fixed_copy A h,fixed_copy A q] at e
    exact ⟨e,h⟩
  rintro ⟨rfl,h⟩
  rw [fixed_copy A h,fixed_copy A h]

theorem fixed_in_both (X : A.M.Sub I) :
    (∀ g : LocalPerm, L(g,X) = X) ↔
      (∃ U : A.M.Sub I, ι(0,U) = X) ∧ (∃ V : A.M.Sub I, ι(1,V) = X) := by
  refine ⟨fun h => ⟨⟨X,fixed_copy A h 0⟩,⟨X,fixed_copy A h 1⟩⟩,?_⟩
  rintro ⟨⟨U,rfl⟩,⟨V,r⟩⟩
  have h := ((copy_intersection A U V).mp r.symm).2
  rw [fixed_copy A h]
  exact h

local notation "rot(" c "," X ")" => apply₀((GaussianModel.action G (Symmetry.rotation c)),X)

include closed inside least in
theorem rotation_in_frame (c : UnitPair) {U : A.M.Sub Unit} (u : U ∈ D) : rot(c,U) ∈ D := by
  let T : Sublattice W := ⟨{X | rot(c,X) ∈ D},
    fun X x Y y => by change rot(c,(X ⊔ Y)) ∈ D; rw [Hom.app_sup]; exact D.sup_mem x y,
    fun X x Y y => by change rot(c,(X ⊓ Y)) ∈ D; rw [Hom.app_inf]; exact D.inf_mem x y⟩
  have h : IsClosed (T : Set W) := closed.preimage
    (show Continuous (fun X : W => rot(c,X)) from by fun_prop)
  suffices ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn T from least T h this u
  intro ξ t
  have eq := A.filtration_smul (Symmetry.rotation c) (ofCoeffs ξ)
  rw [rotate_ofCoeffs] at eq
  exact Eq.mp (congrArg (fun f : A.M.Filtration => f.step t ∈ D) eq) (inside _ t)

include closed inside least in
theorem copy_in_frame (i : Fin 2) {U : A.M.Sub Unit} (u : U ∈ D) : ι(i,U) ∈ D := by
  unfold Symmetry.copy
  exact rotation_in_frame A closed inside least _ u

end HeightGeometry.Frame
