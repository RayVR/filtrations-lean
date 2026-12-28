import CentralVariance
import GeneratedFrame

/-!
# Distinct atoms give disjoint central subspaces
-/

noncomputable section
open NumberField Discrete Discrete.PartitionProfile MeasureTheory Function Filter
open scoped NNReal
namespace HeightGeometry.Frame
open FlatLaw Gaussian RankModule ValuedModule
variable (ρ : ProbabilityMeasure ℝ≥0)
  {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (law : Tower.FrameLaw A (rescaled ρ))
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "Act(" g ")" => (GaussianModel.action G (Symmetry.ofLocalPerm g))
local notation "fixes(" g "," X ")" => (ValuedModule.Reduction.app (Hom.toReduction Act(g)) X = X)
local notation "part(" U "," X ")" => (U ⊓ ValuedModule.Sub.pow X _)
variable {T : Type} (a : T → ℝ≥0) (inj : Injective a)


include law inj in
theorem central_atoms :
    ∃ X Y : T → A.M.Sub Unit,
      (∀ i, X i ⊓ Y i = ⊥) ∧ (∀ i, ∀ {I : Type} [Fintype I] (U : A.M.Sub I),
        part(U,(X i)) ⊔ part(U,(Y i)) = U) ∧
      (∀ i, ∀ g : LocalPerm, fixes(g,(X i))) ∧
      (∀ i, dim (X i) = (ρ : Measure ℝ≥0).real {a i}) ∧
      (∀ i j, i ≠ j → dim (X i ⊓ X j) = 0) ∧
      ∀ i, ∀ C : Sublattice (A.M.Sub Unit), IsClosed (C : Set (A.M.Sub Unit)) →
        (∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn C) → X i ∈ C := by
  obtain ⟨D,dd,dc,t,b,all,least⟩ := minimal_flat A
  obtain ⟨Ω,m,P,E,h⟩ := representation dd t b (one G)
  choose X Y x y ex _ u v d g using fun i =>
    variance_event ρ A h all dc t b law (measurableSet_singleton (a i))
  refine ⟨X,Y,u,fun i _ _ U => central_split A all dd (x i) (y i) (u i) (v i) (g i) U,
    fun i f => (g i f).1,d,?_,fun i C c s => least C c s (x i)⟩
  intro i j ne
  have z : E (X i) ∩ E (X j) =ᵐ[(P : Measure Ω)] (∅ : Set Ω) := by
    filter_upwards [ex i,ex j] with ω r s
    apply iff_of_false _ id
    intro l
    have w := r.mp l.1
    have q := s.mp l.2
    simp only [Set.mem_preimage,Set.mem_singleton_iff] at w q
    exact ne (inj (w.symm.trans q))
  exact (h.2 _ (x i) _ (x j)).symm.trans ((measureReal_congr z).trans measureReal_empty)

end HeightGeometry.Frame
