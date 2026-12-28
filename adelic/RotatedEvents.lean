import RotatedPath

/-!
# The representation respects every rotation

A rotation acts on the events by inverse image on the
site sequence. The identity extends from linear tests by
continuity in the rank metric.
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

variable (c : UnitPair)
local notation "rot(" c "," X ")" => (Reduction.app
  (Hom.toReduction (GaussianModel.action G (Symmetry.rotation c))) X)
local notation "path(" c ")" => (fun (ω : Sites) (i : Site) =>
  Finsupp.linearCombination ℝ ω (rotateCoeffs c v(i)))
local notation "in₂(" ν ")" => (Measure.map path(c) mix(ν))

include closed inside least

include t steps in
theorem rotated_events (U : A.M.Sub Unit) (u : U ∈ D) :
    T rot(c,U) =ᵐ[R] path(c) ⁻¹' T U := by
  let f := A.action (Symmetry.rotation c)
  have a : Law D R (fun Z => T (f.app Z)) := by
    refine ⟨fun _ => t.1 _,fun Y y Z z => ?_⟩
    have r := t.2 _ (rotation_in_frame A closed inside least c y)
      _ (rotation_in_frame A closed inside least c z)
    rw [← Hom.app_inf] at r
    exact r.trans (f.dim_app _)
  have b : Law D R (fun Z => path(c) ⁻¹' T Z) := by
    have m := path_measurable c
    have k : Measure.map path(c) R = R := rotation_law c ρ₀
    refine ⟨fun _ => m (t.1 _),fun Y y Z z => ?_⟩
    have r := t.2 Y y Z z
    rw [← k,Measure.real_def,Measure.map_apply m ((t.1 _).inter (t.1 _))] at r
    exact r
  obtain ⟨J,j,h⟩ := a.agreement closed b
  have all (ξ) : (A.filtration (ofCoeffs ξ)).StepsIn J := by
    intro r
    apply (h _).mpr
    refine ⟨inside _ _,?_⟩
    change T rot(c,st(ξ,r)) =ᵐ[R] path(c) ⁻¹' T st(ξ,r)
    rw [rotated_step]
    refine (steps _ _).trans ?_
    have eq : Measure.map path(c) R = R := rotation_law c ρ₀
    have k := steps ξ r
    rw [← eq] at k
    rw [← path_score,preimage_comp]
    exact (ae_of_ae_map (path_measurable c).aemeasurable k).mono fun _ e => e.symm
  exact ((h _).mp (least J j all u)).2

include top bot fixed in
theorem invariant_rotation (d : D.IsDistributive) (U : A.M.Sub Unit) (u : U ∈ D) :
    dim (rot(c,U) ⊓ X) = dim (U ⊓ X) := by
  obtain ⟨σ,_,_,w⟩ := frame_exists A
  obtain ⟨Ω,m,P,E,h⟩ := representation d top bot (one G)
  obtain ⟨T,t,s,_,_⟩ := site_representation σ A h inside closed top bot w least
  obtain ⟨ν,le,l,_,p⟩ := trace_law σ A inside closed top bot fixed w least t s d
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ le
  have e := (rotated_events σ A inside closed least t s c U u).filter_mono (ae_mono l)
  rw [← p _ (rotation_in_frame A closed inside least c u),← p U u,
    measureReal_congr e,Measure.real_def,
    ← Measure.map_apply (path_measurable c) (t.1 U),rotation_law,Measure.real_def]

end HeightGeometry.Frame
