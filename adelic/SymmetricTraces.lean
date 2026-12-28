import RotatedEvents

/-!
# The trace is unchanged on every image of the frame

All symmetries are products of local permutations and
rotations. A rotation moves a local permutation to another
one. The trace on the coefficient frame therefore gives
the trace on every symmetric image of that frame.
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

local notation "action(" σ "," U ")" => apply₀((GaussianModel.action G σ),U)
local notation "rot(" c "," X ")" => action((Symmetry.rotation c),X)

include d closed inside least top bot fixed

theorem transport_frame (σ : Symmetry) :
    ∀ U ∈ D, ∀ g : LocalPerm, ∃ V ∈ D, ∃ k : LocalPerm,
      action(σ,L(g,U)) = L(k,V) ∧ dim (V ⊓ X) = dim (U ⊓ X) := by
  induction σ using Symmetry.induction_on with
  | renamed r =>
    intro U u g
    refine ⟨U,u,r*g,?_,rfl⟩
    rw [map_mul,map_mul,Hom.mul_app]
  | rotated c =>
    intro U u g
    obtain ⟨k,m⟩ := exists_smul_rotate g
    refine ⟨rot(c,U),rotation_in_frame A closed inside least c u,k,?_,
      invariant_rotation A inside closed top bot fixed least c d U u⟩
    have e : Symmetry.ofLocalPerm k * Symmetry.rotation c =
        Symmetry.rotation c * Symmetry.ofLocalPerm g :=
      Subtype.ext (funext (m c))
    have a := congrArg A.action e
    rw [map_mul,map_mul] at a
    exact congrArg (fun f : A.M.Hom A.M => f.app U) a.symm
  | mul σ τ a b =>
    intro U u g
    obtain ⟨Y,y,k,h,e⟩ := b U u g
    obtain ⟨V,v,l,p,f⟩ := a Y y k
    refine ⟨V,v,l,?_,f.trans e⟩
    rw [map_mul,Hom.mul_app,h,p]

theorem symmetric_trace (U : A.M.Sub Unit) (u : U ∈ D) (σ : Symmetry) :
    dim (action(σ,U) ⊓ X) = dim (U ⊓ X) := by
  obtain ⟨V,_,g,p,e⟩ := transport_frame A d closed inside least top bot fixed σ U u 1
  simp only [map_one,Hom.one_app] at p
  have k := (Act(g)).dim_app (V ⊓ X)
  rw [Hom.app_inf,fixed g] at k
  rw [p,k,e]

theorem symmetric_distance (U : A.M.Sub Unit) (u : U ∈ D) (σ : Symmetry) :
    dist X action(σ,U) = dist X U := by
  have k := symmetric_trace A d closed inside least top bot fixed U u σ
  rw [inf_comm,inf_comm U X] at k
  rw [MetricLattice.dist_eq,MetricLattice.dist_eq]
  have a : dim action(σ,U) = dim U := (A.action σ).dim_app U
  change val _ = val _ at k a
  linarith only [k,a,val_sup_add_val_inf X action(σ,U),val_sup_add_val_inf X U]

theorem fixed_all (x : X ∈ D) (σ : Symmetry) : action(σ,X) = X :=
  (dist_eq_zero.mp ((symmetric_distance A d closed inside least top bot fixed X x σ).trans
    (dist_self X))).symm

end HeightGeometry.Frame
