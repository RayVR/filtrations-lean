import HahnMixture
import BinaryTraces

/-!
# Distance to a single frame

For a fixed subspace with trace ν the best decision at
each variance uses the majority of the mass. Its rank error
is half of one minus the total variation of ρ minus 2ν.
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

theorem variation_price {S : Set ℝ≥0}
    (k : IsHahnDecomposition ρ₀ (ν + ν) S) :
    ν.real univ + Measure.real ρ₀ S - 2 * ν.real S = distBest(ρ,ν) := by
  rw [k.tvDist_eq,measureReal_add_apply,measureReal_add_apply,
    measureReal_compl k.measurableSet,measureReal_compl k.measurableSet,probReal_univ (μ := ρ₀)]
  ring

include t in
omit [IsFiniteMeasure ν] in
theorem trace_distance
    (price : ∀ U ∈ D, Measure.real mix(ν) (T U) = dim (U ⊓ X))
    (U : A.M.Sub Unit) (u : U ∈ D) :
    dist X U = dim X + Measure.real R (T U) - 2 * Measure.real mix(ν) (T U) := by
  rw [t.mass u,price U u,inf_comm U X,MetricLattice.dist_eq]
  change _ = val X + val U - 2 * val (X ⊓ U)
  linarith only [val_sup_add_val_inf X U]

include t onto code le top in
theorem closest_event
    (below : mix(ν) ≤ R)
    (inv : Measure.map observed mix(ν) = ν)
    (price : ∀ U ∈ D, Measure.real mix(ν) (T U) = dim (U ⊓ X)) :
    ∃ Y ∈ D, (∀ g : LocalPerm, fixes(g,Y)) ∧ dist X Y = distBest(ρ,ν) ∧
      ∀ U ∈ D, dist X Y ≤ dist X U := by
  obtain ⟨S,k⟩ := exists_isHahnDecomposition ρ₀ (ν+ν)
  have s := (estimate_measurable row₀ V₀) k.measurableSet
  obtain ⟨Y,y,r⟩ := onto _ s
  have same := measureReal_congr r
  have sub := measureReal_congr (r.filter_mono (ae_mono below))
  have fst := observed_variance ρ binary_injective (fun _ => rfl) binary_weight
  have read {M : Measure Sites} {N : Measure ℝ≥0} (e : M.map observed = N) :
      M.real (observed ⁻¹' S) = N.real S := by
    rw [← e,Measure.real_def,Measure.real_def,Measure.map_apply
      (estimate_measurable row₀ V₀) k.measurableSet]
  refine ⟨Y,y,(code Y y).mpr ⟨S,k.measurableSet,r⟩,?_,?_⟩
  · have full : dim X = ν.real univ := by
      have m := price ⊤ top
      rw [top_inf_eq,measureReal_congr ((t.full top (one G)).filter_mono (ae_mono below))] at m
      have total := congrArg (fun M : Measure ℝ≥0 => M.real univ) inv
      rw [Measure.real_def,Measure.map_apply
        (estimate_measurable row₀ V₀) MeasurableSet.univ,preimage_univ] at total
      exact m.symm.trans total
    rw [trace_distance ρ A t price Y y,full,same,sub,read fst,read inv,variation_price ρ k]
  intro U u
  have h := best_event (hahn_mixture ρ le k) (t.1 U)
  rw [measureReal_add_apply,measureReal_add_apply] at h
  rw [trace_distance ρ A t price Y y,trace_distance ρ A t price U u,same,sub]
  linarith only [h]

end HeightGeometry.Frame
