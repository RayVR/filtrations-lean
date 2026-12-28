import RestrictedMinimum
import FullCopies

/-!
# Optimization within a family closed under the two copies

A local permutation may move an element outside the family.
It suffices that the family contain both disjoint copies of
each member. The least minimizer is invariant.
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

variable (f : A.M.Sub I → ℝ) (cont : Continuous f)
  (stable : ∀ (g : LocalPerm) (X : A.M.Sub I), f ((A.action (Symmetry.ofLocalPerm g)).app X) = f X)
  {D : Sublattice (A.M.Sub I)}
  (closed : IsClosed (D : Set (A.M.Sub I))) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
  (copies : ∀ i : Fin 2, ∀ X ∈ D, (A.action (Symmetry.copy i)).app X ∈ D)
  (low : BddBelow (range f))
  (sub : ∀ X ∈ D, ∀ Y ∈ D, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y)

include cont stable

theorem local_to_copy (i : Fin 2) (X : A.M.Sub I) : f ι(i,X) = f X := by
  have h : IsClosed {Y : A.M.Sub I | f ι(i,Y) = f Y} :=
    isClosed_eq (cont.comp (show Continuous (fun Y : A.M.Sub I => ι(i,Y)) by fun_prop)) cont
  refine closure_minimal ?_ h (A.dense I X)
  intro Y y
  obtain ⟨s,k⟩ := (copy_on_diagram A i y).exists
  change f ι(i,Y) = f Y
  rw [← k,stable]

include closed top bot copies low sub

theorem copy_restricted :
    ∃ Y ∈ D, (∀ g : LocalPerm, L(g,Y) = Y) ∧ ∀ X ∈ D, f Y ≤ f X := by
  obtain ⟨Y,y,u,k⟩ := Optimization.least_restricted closed top bot f cont low sub
  have e (i : Fin 2) : Y = ι(i,Y) :=
    eq_of_le_of_val_le (k _ (copies i Y y) (local_to_copy A f cont stable i Y).le)
      ((C(i)).dim_app Y).le
  exact ⟨Y,y,((copy_intersection A Y Y).mp ((e 0).symm.trans (e 1))).2,u⟩

end HeightGeometry.Frame
