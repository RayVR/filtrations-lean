import SymmetricTraces
import TraceDistance

/-!
# Best approximation to an invariant subspace by a single frame

The binary intersection ranks determine a unique finite
variance measure. They determine the exact distance to all
symmetric images of the generated frame. An event fixed by
the full symmetry monoid attains this distance.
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

variable {T : A.M.Sub Unit → Set (Site → ℝ)}
  (t : Law D (rescaled ρ) T)
  (steps : ∀ (ξ : Site →₀ ℝ) (s : ℝ),
    T ((A.filtration (ofCoeffs ξ)).step s) =ᵐ[(rescaled ρ : Measure (Site → ℝ))]
      (fun ω : Site → ℝ => Finsupp.linearCombination ℝ ω ξ) ⁻¹' Ici s)
  (onto : ∀ B : Set (Site → ℝ), MeasurableSet B →
    ∃ X ∈ D, T X =ᵐ[(rescaled ρ : Measure (Site → ℝ))] B)
local notation "mix(" ν ")" => (Measure.map rescale (Measure.prod ν γ))
local notation "ρ₀" => (ρ : Measure ℝ≥0)

variable {ν : Measure ℝ≥0} [IsFiniteMeasure ν] (le : ν ≤ (ρ : Measure ℝ≥0))
  (d : D.IsDistributive)
  (code : ∀ X ∈ D, (∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app X = X) ↔
    ∃ S : Set ℝ≥0, MeasurableSet S ∧
      T X =ᵐ[(rescaled ρ : Measure (Site → ℝ))] observed ⁻¹' S)
local notation "distBest(" ρ "," ν ")" => ((1 - tvDist (ρ : Measure ℝ≥0) (ν+ν))/2)

local notation "action(" σ "," U ")" => (Reduction.app
  (Hom.toReduction (GaussianModel.action G σ)) U)
local notation "bitPrice(" ν "," a ")" =>
  (Measure.real mix(ν) profile(std,a))

include le in
omit [IsFiniteMeasure ν] in
theorem mixture_inverse : Measure.map observed mix(ν) = ν := by
  have a := (sample_variance ρ binary_injective (fun _ => rfl) binary_weight).filter_mono
    (ae_mono (Measure.prod_mono le (le_refl γ)))
  rw [Measure.map_map (estimate_measurable row₀ V₀) rescale_measurable]
  erw [Measure.map_congr a,Measure.map_fst_prod,measure_univ,one_smul]

include le in
omit [IsFiniteMeasure ν] in
theorem unique_bit_price {η : Measure ℝ≥0} (w : η ≤ ρ₀)
    (same : ∀ a, bitPrice(η,a) = bitPrice(ν,a)) : η = ν := by
  have : IsFiniteMeasure η := isFiniteMeasure_of_le _ w
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ le
  exact (mixture_inverse ρ w).symm.trans
    ((congrArg (Measure.map observed) (binary_measures same)).trans (mixture_inverse ρ le))

include inside closed top bot least d fixed law in
theorem nearest_frame :
    ∃ ν : Measure ℝ≥0, ν ≤ ρ₀ ∧
      (∀ a : ℝ, bitPrice(ν,a) = dim (st(std,a) ⊓ X)) ∧
      (∀ η : Measure ℝ≥0, η ≤ ρ₀ →
        (∀ a : ℝ, bitPrice(η,a) = dim (st(std,a) ⊓ X)) → η = ν) ∧
      (X ∈ D ↔ tvDist ρ₀ (ν+ν) = 1) ∧
      ∃ Y ∈ D, (∀ σ : Symmetry, action(σ,Y) = Y) ∧
        dist X Y = distBest(ρ,ν) ∧ ∀ U ∈ D, ∀ σ : Symmetry, dist X Y ≤ dist X action(σ,U) := by
  obtain ⟨Ω,m,P,E,h⟩ := representation d top bot (one G)
  obtain ⟨T,t,s,o,c⟩ := site_representation ρ A h inside closed top bot law least
  obtain ⟨ν,u,b,k,p⟩ := trace_law ρ A inside closed top bot fixed law least t s d
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ u
  have j (a : ℝ) : bitPrice(ν,a) = dim (st(std,a) ⊓ X) :=
    (measureReal_congr ((s std a).filter_mono (ae_mono b))).symm.trans (p _ (inside std a))
  obtain ⟨Y,y,f,r,w⟩ := closest_event ρ A top t o u c b k p
  refine ⟨ν,u,j,fun η l e => unique_bit_price ρ u l (fun a => (e a).trans (j a).symm),?_,
    Y,y,fixed_all A d closed inside least top bot f y,r,?_⟩
  · constructor
    · intro x
      have l := w X x
      rw [dist_self] at l
      linarith only [dist_nonneg (x := X) (y := Y),l,r]
    intro eq
    have a : dist X Y = 0 := r.trans (by rw [eq]; norm_num)
    rwa [dist_eq_zero.mp a]
  intro U v σ
  rw [symmetric_distance A d closed inside least top bot fixed U v σ]
  exact w U v

end HeightGeometry.Frame
