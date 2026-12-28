import RestrictedFrame
import InvariantMeasures

/-!
# The conditional frame law for any fixed element

Local symmetries imply invariance of all joint ranks under
the disjoint copies. Therefore one finite measure on the
variance line gives every intersection rank in the frame.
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

include h inside x fixed

theorem marked_stable (i : ℕ) : Measure.map block(i) marked(X) = marked(X) := by
  apply by_linear_tests
  intro ξ
  have m : Measurable val₀(ξ) :=
    Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
  rw [Measure.map_map m (block_measurable i)]
  have e : val₀(ξ) ∘ block(i) = val₀(copy ξ i) :=
    funext fun ω => (Finsupp.linearCombination_mapDomain ℝ (v' := ω) sites(i) ξ).symm
  rw [e]
  apply Measure.ext_of_Ici
  intro t
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← Measure.real_def,← Measure.real_def,marked_rank A h inside x,marked_rank A h inside x]
  obtain ⟨g,eq⟩ := move_profile pick(i) ξ
  have r : (Act(g)).app st(ξ,t) = st(copy ξ i,t) := by
    have c := A.filtration_smul (Symmetry.ofLocalPerm g) (ofCoeffs ξ)
    change A.filtration (g • ofCoeffs ξ) = _ at c
    rw [eq] at c
    exact congrArg (fun f : A.M.Filtration => f.step t) c.symm
  have z := (Act(g)).dim_app (st(ξ,t) ⊓ X)
  rwa [(Act(g)).app_inf,r,fixed g] at z

include law in
theorem marked_mixture :
    marked(X) = ((Measure.map Z₀ (P.restrict (E X))).prod γ).map rescale := by
  have le : marked(X) ≤ (rescaled ρ : Measure Sites) := by
    rw [← coord_distribution ρ A h inside law]
    exact Measure.map_mono Measure.restrict_le_self (coord_measurable A h)
  have k := invariant_measure ρ (marked_stable A h inside x fixed)
    (Measure.absolutelyContinuous_of_le le)
  rwa [Measure.map_map (estimate_measurable row₀ V₀) (coord_measurable A h)] at k

end HeightGeometry.Frame
