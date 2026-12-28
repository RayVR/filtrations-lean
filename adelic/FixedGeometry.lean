import CrossSplit
import AdjoinSubspace
import SplitInterval

/-!
# Every invariant subspace is compatible with an entire frame

It can be adjoined to that distributive lattice. Two
complementary invariant subspaces split the whole model,
even if neither one belongs to a single frame.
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

variable {X Y U V : A.M.Sub Unit} (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
  (fixed : ∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app X = X)
  (also : ∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app Y = Y)
  (sep : IsCompl X Y)
open FlatLaw

include d closed inside least top bot

theorem complementary (u : U ∈ D) : ∃ V ∈ D, IsCompl U V := by
  obtain ⟨Ω,m,R,E,h⟩ := representation d top bot (one G)
  obtain ⟨B,b,r⟩ := generated_events A h inside closed least u
  obtain ⟨_,V,_,v,_,q⟩ := all_events A h inside closed top bot b
  have z : E V =ᵐ[(R : MeasureTheory.Measure Ω)] (E U)ᶜ := by
    filter_upwards [q,r] with ω e k
    exact e.trans (not_congr k.symm)
  obtain ⟨a,c⟩ := (h.complement_iff top bot (one G) u v).mp z
  exact ⟨V,v,IsCompl.of_eq a c⟩

include fixed

theorem invariant_join : ∀ U ∈ D, ∀ V ∈ D, X ⊓ (U ⊔ V) = X ⊓ U ⊔ X ⊓ V := by
  intro U u V v
  obtain ⟨Q,q,e⟩ := complementary A d closed inside least top bot u
  have a := fixed_parts (I := Unit) (X := X) A d closed inside least u q e fixed
  rw [Sub.pow_unit,Sub.pow_unit] at a
  apply JetGeometry.split_modular e a.symm
  rw [← d V v U u Q q,e.sup_eq_top,inf_top_eq]

theorem fixed_adjoin :
    ∃ C : Sublattice W, D ≤ C ∧ X ∈ C ∧ C.IsDistributive :=
  adjoin_distributive d top bot (invariant_join A d closed inside least top bot fixed)

include sep also

theorem invariant_pair (u : U ∈ D) : U ⊓ X ⊔ U ⊓ Y = U := by
  obtain ⟨Q,q,e⟩ := complementary A d closed inside least top bot u
  have a := fixed_parts (I := Unit) (X := X) A d closed inside least u q e fixed
  have b := fixed_parts (I := Unit) (X := Y) A d closed inside least u q e also
  simp only [Sub.pow_unit] at a b
  have w := JetGeometry.split_join e a.symm b.symm
  rw [sep.sup_eq_top,top_inf_eq,inf_comm X,inf_comm Y] at w
  exact w.symm

omit d closed inside least top bot in
theorem invariant_split :
    ∀ {I : Type} [Fintype I] (T : A.M.Sub I), part(T,X) ⊔ part(T,Y) = T := by
  obtain ⟨D,d,c,t,b,s,l⟩ := minimal_flat A
  have steps (Z : W) (z : Z ∈ A.steps) : Z ⊓ X ⊔ Z ⊓ Y = Z := by
    obtain ⟨⟨u,r⟩,rfl⟩ := z
    obtain ⟨g,ξ,rfl⟩ := u.exists_eq
    have v := invariant_pair A d c s l t b fixed also sep (s ξ r)
    have f := congrArg (fun V : W => L(g,V)) v
    have k : L(g,st(ξ,r)) = (A.filtration (g • ofCoeffs ξ)).step r :=
      congrArg (fun z : A.M.Filtration => z.step r)
        (A.filtration_smul (Symmetry.ofLocalPerm g) (ofCoeffs ξ)).symm
    simp only [Hom.app_sup,Hom.app_inf,fixed g,also g,k] at f
    exact f
  intro I _ T
  have h : IsClosed {U : A.M.Sub I | part(U,X) ⊔ part(U,Y) = U} :=
    isClosed_eq (by fun_prop) continuous_id
  exact closure_minimal (fun U u => split_definable sep.inf_eq_bot sep.sup_eq_top
    U steps u) h (A.dense I T)

end HeightGeometry.Frame
