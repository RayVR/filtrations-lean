import FullCopies

/-!
# A full copy splits along the frame of the other copy

The split holds at every threshold, also at an atom.
It extends to arbitrary subspaces in all finite powers.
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

variable {P Q : A.M.Sub Unit} (p : P ∈ D) (q : Q ∈ D) (sep : IsCompl P Q)
local notation "side(" X "," P ")" => part(ι(1,X),ι(0,P))

include d closed inside least p q sep

theorem separate_step {Z : A.M.Sub Unit} (z : Z ∈ A.steps) :
    ι(1,Z) ⊓ ι(0,P) ⊔ ι(1,Z) ⊓ ι(0,Q) = ι(1,Z) := by
  obtain ⟨⟨u,t⟩,rfl⟩ := z
  obtain ⟨g,ξ,rfl⟩ := u.exists_eq
  obtain ⟨k,r⟩ := separate_actions A ![1,g]
  have keep (U : W) : L(k,ι(0,U)) = ι(0,U) := by rw [r]; simp
  have move : L(k,ι(1,st(ξ,t))) = ι(1,((A.filtration (g • ofCoeffs ξ)).step t)) := by
    rw [r]
    exact congrArg (fun U : W => ι(1,U))
      (congrArg (fun z : A.M.Filtration => z.step t)
        (A.filtration_smul (Symmetry.ofLocalPerm g) (ofCoeffs ξ)).symm)
  have e : ι(1,st(ξ,t)) ⊓ ι(0,P) ⊔ ι(1,st(ξ,t)) ⊓ ι(0,Q) = ι(1,st(ξ,t)) := by
    rw [← d _ (copy_in_frame A closed inside least 1 (inside ξ t))
      _ (copy_in_frame A closed inside least 0 p) _ (copy_in_frame A closed inside least 0 q),
      ← Hom.app_sup,sep.sup_eq_top,Reduction.app_top,inf_top_eq]
  have b := congrArg (fun U : W => L(k,U)) e
  simp only [Hom.app_sup,Hom.app_inf,keep,move] at b
  exact b

theorem cross_split (X : A.M.Sub I) : side(X,P) ⊔ side(X,Q) = ι(1,X) := by
  have c : IsClosed {Y : A.M.Sub I | side(Y,P) ⊔ side(Y,Q) = ι(1,Y)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ c (A.dense I X)
  intro U u
  let s : Set W := (C(1)).app '' A.steps
  have a : ι(0,P) ⊓ ι(0,Q) = ⊥ := by rw [← Hom.app_inf,sep.inf_eq_bot,Reduction.app_bot]
  have b : ι(0,P) ⊔ ι(0,Q) = ⊤ := by rw [← Hom.app_sup,sep.sup_eq_top,Reduction.app_top]
  have v : IsDefinableFrom s ι(1,U) := IsDefinableFrom.app u C(1) (mapsTo_image _ _)
  apply split_definable a b _ _ v
  rintro _ ⟨Z,z,rfl⟩
  exact separate_step A d closed inside least p q sep z

theorem fixed_parts {X : A.M.Sub I} (fixed : ∀ g : LocalPerm, L(g,X) = X) :
    part(X,P) ⊔ part(X,Q) = X := by
  apply action_inj A C(0)
  have e := cross_split A d closed inside least p q sep X
  rw [fixed_copy A fixed] at e
  simp only [Hom.app_sup,Hom.app_inf,Reduction.app_pow,fixed_copy A fixed]
  exact e

end HeightGeometry.Frame
