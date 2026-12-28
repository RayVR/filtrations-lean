import ReductionEvents

/-!
# One closed sublattice with exact reduction at every depth

The lattice contains the steps for every coefficient vector.
Its definition asks for exactness against all members of the
original flat. Both sums and intersections are preserved.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
open Gaussian Discrete Discrete.PartitionProfile
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
local notation "at₀(" v "," n "," X ")" =>
  (ValuedModule.Reduction.app
    (reduction (LocalLattices.toIntegralStructure (AdelicModel.lattices A v)) n) X)
local notation "Pl" => (HeightOneSpectrum (𝓞 F))

theorem reduction_flat :
    ∃ D : Sublattice (A.M.Sub Unit), D.IsDistributive ∧ IsClosed (D : Set (A.M.Sub Unit)) ∧
      ⊤ ∈ D ∧ ⊥ ∈ D ∧ (∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D) ∧
      ∀ (v : Pl) (n : ℕ) [NeZero n], ∀ X ∈ D, ∀ Y ∈ D,
        at₀(v,n,(X ⊔ Y)) = at₀(v,n,X) ⊔ at₀(v,n,Y) ∧
        at₀(v,n,(X ⊓ Y)) = at₀(v,n,X) ⊓ at₀(v,n,Y) := by
  obtain ⟨D,dis,c,t,b,all⟩ := Frame.closed_events A.toGaussianModel
  let good (X : A.M.Sub Unit) : Prop :=
    ∀ (v : Pl) (n : ℕ) [NeZero n], ∀ Z ∈ D,
      at₀(v,n,(X ⊔ Z)) = at₀(v,n,X) ⊔ at₀(v,n,Z)
  have k : IsClosed {X | good X} := by
    simp only [good,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun Z => isClosed_iInter fun _ => stable_closed _ Z
  let C : Sublattice (A.M.Sub Unit) := ⟨{X | X ∈ D ∧ good X},
    fun _ x _ y => ⟨D.sup_mem x.1 y.1,fun v n h =>
      stable_sum _ (x.2 v n) (y.2 v n) y.1⟩,
    fun _ x _ y => ⟨D.inf_mem x.1 y.1,fun v n h =>
      stable_inter _ (x.2 v n) (y.2 v n) y.1⟩⟩
  refine ⟨C,fun X x Y y Z z => dis X x.1 Y y.1 Z z.1,c.inter k,
    ⟨t,?_⟩,⟨b,?_⟩,fun ξ a => ⟨all ξ a,?_⟩,?_⟩
  · intro v n h Z _
    simp
  · intro v n h Z _
    simp
  · obtain ⟨Z,z,_,cover,away⟩ := strict_event A c ξ a (all _)
    intro v n h
    exact reduction_on_pair _ dis (all ξ a) z cover (away v n)
  intro v n h X x Y y
  have eq := x.2 v n Y y.1
  exact ⟨eq,(reduction_iff _ X Y).mpr eq⟩

end HeightGeometry.Tower
