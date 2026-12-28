import FixedGeometry
import LawAgreement

/-!
# The trace of a fixed subspace on the frame

Every fixed subspace of the whole model gives a finite
measure on the variance line dominated by the original
law. Its Gaussian mixture gives all intersection ranks
with the generated coefficient frame.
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

include inside closed least law t steps

include h in
theorem frame_agreement (U : A.M.Sub Unit) (u : U ∈ D) :
    E U =ᵐ[P] readSite ⁻¹' T U := by
  have m := coord_measurable A h
  have g : Law D P (fun V => readSite ⁻¹' T V) := by
    refine ⟨fun V => m (t.1 V),fun V v Y y => ?_⟩
    have r := t.2 V v Y y
    rw [← coord_distribution ρ A h inside law,Measure.real_def,
      Measure.map_apply m ((t.1 V).inter (t.1 Y))] at r
    exact r
  obtain ⟨C,c,k⟩ := h.agreement closed g
  have s (ξ) : (A.filtration (ofCoeffs ξ)).StepsIn C := by
    intro a
    have l : Measurable val₀(ξ) :=
      Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
    have p := (pullback_events ρ A h inside law (t.1 _) (l measurableSet_Ici)).mp (steps ξ a)
    exact (k _).mpr ⟨inside ξ a,(sampled_step A h inside ξ a).trans p.symm⟩
  exact ((k _).mp (least C c s u)).2

include top bot fixed in
theorem trace_law (d : D.IsDistributive) :
    ∃ ν : Measure ℝ≥0, ν ≤ ρ₀ ∧ mix(ν) ≤ R ∧
      Measure.map observed mix(ν) = ν ∧
      ∀ U ∈ D, Measure.real mix(ν) (T U) = dim (U ⊓ X) := by
  obtain ⟨C,l,x,w⟩ := fixed_adjoin A d closed inside least top bot fixed
  obtain ⟨Ω,m,P,E,k⟩ := representation w (l top) (l bot) (one G)
  let Q := (P : Measure Ω)
  have h : Law D Q E := ⟨k.1,fun U u V v => k.2 U (l u) V (l v)⟩
  let y (ω : Ω) (i : Site) := FlatLaw.read E (A.filtration (ofCoeffs v(i))) ω
  let ν := (Q.restrict (E X)).map (observed ∘ y)
  have mz : Measurable (observed ∘ y) := (estimate_measurable row₀ V₀).comp (coord_measurable A h)
  have e : (Q.restrict (E X)).map y = mix(ν) :=
    marked_mixture ρ A k (fun ξ s => l (inside ξ s)) x fixed law
  refine ⟨ν,?_,?_,?_,?_⟩
  · rw [← variance_distribution ρ A h inside law binary_injective (fun _ => rfl) binary_weight]
    exact Measure.map_mono Measure.restrict_le_self mz
  · rw [← e,← coord_distribution ρ A h inside law]
    exact Measure.map_mono Measure.restrict_le_self (coord_measurable A h)
  · rw [← e,Measure.map_map (estimate_measurable row₀ V₀) (coord_measurable A h)]
  intro U u
  rw [← e,Measure.real_def,Measure.map_apply (coord_measurable A h) (t.1 U),
    Measure.restrict_apply ((coord_measurable A h) (t.1 U)),← Measure.real_def]
  refine Eq.trans (measureReal_congr ?_) (k.2 _ (l u) _ x)
  filter_upwards [frame_agreement ρ A h inside closed law least t steps U u] with ω a
  exact and_congr a.symm Iff.rfl

end HeightGeometry.Frame
