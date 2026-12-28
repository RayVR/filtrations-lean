import GeneratedFrame

/-!
# A representation of the generated lattice on the actual site space

The rank metric is probability of symmetric difference.
The representation is onto modulo null sets. Each threshold
is a half space and each fixed element is a variance event.
-/

noncomputable section
open NumberField Discrete Discrete.PartitionProfile MeasureTheory ProbabilityTheory
  Function Filter Topology
open scoped NNReal
namespace HeightGeometry.Frame
open Mixture FlatLaw
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "Samples" => (ℝ≥0 × (Site → ℝ))
local notation "μ(" ρ ")" => (Measure.prod (↑ρ : Measure ℝ≥0) SiteLaw.law)
local notation "lin(" ξ "," ω ")" => (Finsupp.linearCombination ℝ (Prod.snd ω) ξ)
local notation "scale(" ω ")" => (Real.sqrt (Prod.fst (ω : Samples):ℝ≥0))
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))

local notation "Vec" => (Site →₀ ℝ)
local notation "Sites" => (Site → ℝ)
local notation "bit" => ((2,0) : Site)
local notation "V₀" => (SiteLaw.weight bit)
local notation "row₀" => (fun i : ℕ => ((2,i) : Site))
local notation "observed" => (fun ω : Sites => varianceOf V₀ (ω ∘ row₀))
local notation "val₀(" ξ ")" => (fun ω : Sites => Finsupp.linearCombination ℝ ω ξ)
open Set

local notation "pick(" i ")" => (slot Nat.pairEquiv.toEmbedding i)
local notation "sites(" i ")" => (relabelSite pick(i))
local notation "block(" i ")" => (fun ω : Sites => ω ∘ sites(i))
local notation "γ" => (SiteLaw.law)
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
open Gaussian RankModule
open ValuedModule ValuedLattice RealFiltration
  MetricLattice CompleteMetricLattice Set
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (A.M.Sub Unit)} {E : A.M.Sub Unit → Set Ω}
  (h : Law D P E) (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
  (closed : IsClosed (D : Set (A.M.Sub Unit))) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "v(" i ")" => (Finsupp.single i (1:ℝ))
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration G (ofCoeffs u)) t)
local notation "r(" ξ ")" => FlatLaw.read E (GaussianModel.filtration G (ofCoeffs ξ))
local notation "readSite" => (fun ω (i : Site) => r(v(i)) ω)
local notation "Act(" g ")" => (GaussianModel.action G (Symmetry.ofLocalPerm g))
local notation "fixes(" g "," X ")" => (ValuedModule.Reduction.app (Hom.toReduction Act(g)) X = X)

variable {X : A.M.Sub Unit} (x : X ∈ D)
  (fixed : ∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app X = X)
local notation "marked(" X ")" => (Measure.map readSite (Measure.restrict P (E X)))
local notation "Z₀" => (observed ∘ readSite)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)

variable (law : Tower.FrameLaw A (rescaled ρ))

variable (least : ∀ C : Sublattice (A.M.Sub Unit), IsClosed (C : Set (A.M.Sub Unit)) →
  (∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn C) → D ≤ C)

local notation "R" => (rescaled ρ : Measure Sites)
local notation "profile(" ξ "," t ")" => (val₀(ξ) ⁻¹' Ici t)

include h inside law

theorem pullback_events {S T : Set Sites} (s : MeasurableSet S) (t : MeasurableSet T) :
    (S =ᵐ[R] T) ↔ (readSite ⁻¹' S =ᵐ[P] readSite ⁻¹' T) := by
  rw [← coord_distribution ρ A h inside law,ae_eq_set,ae_eq_set,
    Measure.map_apply (coord_measurable A h) (s.diff t),
    Measure.map_apply (coord_measurable A h) (t.diff s)]
  rfl

include least top bot closed in
theorem site_representation :
    ∃ T : A.M.Sub Unit → Set Sites, Law D R T ∧
      (∀ ξ t, T st(ξ,t) =ᵐ[R] profile(ξ,t)) ∧
      (∀ B : Set Sites, MeasurableSet B → ∃ X ∈ D, T X =ᵐ[R] B) ∧
      (∀ X ∈ D, (∀ g : LocalPerm, fixes(g,X)) ↔
        ∃ S : Set ℝ≥0, MeasurableSet S ∧ T X =ᵐ[R] observed ⁻¹' S) := by
  have rep (U : A.M.Sub Unit) :
      ∃ B : Set Sites, MeasurableSet B ∧ (U ∈ D → E U =ᵐ[P] readSite ⁻¹' B) := by
    by_cases u : U ∈ D
    · obtain ⟨B,b,e⟩ := generated_events A h inside closed least u
      exact ⟨B,b,fun _ => e⟩
    exact ⟨∅,MeasurableSet.empty,fun e => (u e).elim⟩
  choose T t r using rep
  refine ⟨T,⟨t,?_⟩,?_,?_,?_⟩
  · intro U u V v
    rw [← coord_distribution ρ A h inside law,Measure.real_def,
      Measure.map_apply (coord_measurable A h) ((t U).inter (t V)),← Measure.real_def]
    refine Eq.trans (measureReal_congr ?_) (h.2 _ u _ v)
    filter_upwards [r U u,r V v] with ω a b
    exact (and_congr a b).symm
  · intro ξ a
    have m : Measurable val₀(ξ) :=
      Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
    exact (pullback_events ρ A h inside law (t _) (m measurableSet_Ici)).mpr
      ((r _ (inside ξ a)).symm.trans (sampled_step A h inside ξ a))
  · intro B b
    obtain ⟨U,_,u,_,e,_⟩ := all_events A h inside closed top bot b
    exact ⟨U,u,(pullback_events ρ A h inside law (t _) b).mpr ((r U u).symm.trans e)⟩
  intro U u
  rw [visible_iff ρ A h inside closed top bot law u (t _) (r _ u)]
  apply exists_congr
  intro S
  apply and_congr_right
  intro s
  rw [pullback_events ρ A h inside law (t _) ((estimate_measurable row₀ V₀) s)]
  exact ⟨fun b => (r _ u).symm.trans b,fun b => (r _ u).trans b⟩

end HeightGeometry.Frame
