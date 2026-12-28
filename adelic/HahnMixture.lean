import BinaryMeasures

/-!
# A Hahn decomposition survives observation of a frame

Restriction to a set of latent variances commutes with
the mixture. Thus the test for a majority at a given
variance is optimal among all measurable frame events.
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

local notation "γ" => (SiteLaw.law)
local notation "mix(" ν ")" => (Measure.map rescale (Measure.prod ν γ))
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)
local notation "profile(" ξ "," t ")" => (val₀(ξ) ⁻¹' Ici t)
local notation "N" => (gaussianReal 0 1)
local notation "M(" ν ")" => (Measure.map sample (Measure.prod ν N))

local notation "ρ₀" => (ρ : Measure ℝ≥0)
local notation "R" => (rescaled ρ : Measure Sites)
variable {ν : Measure ℝ≥0} [IsFiniteMeasure ν] (le : ν ≤ (ρ : Measure ℝ≥0))
  {S : Set ℝ≥0} (m : MeasurableSet S)

include le m in
theorem restrict_mixture :
    Measure.restrict mix(ν) (observed ⁻¹' S) = mix((ν.restrict S)) := by
  have h := (sample_variance ρ binary_injective (fun _ => rfl) binary_weight).filter_mono
    (ae_mono (Measure.prod_mono le (le_refl γ)))
  have eq : rescale ⁻¹' (observed ⁻¹' S) =ᵐ[ν.prod γ] S ×ˢ univ := by
    filter_upwards [h] with y e
    exact (iff_of_eq (congrArg (· ∈ S) e)).trans
      (and_iff_left trivial).symm
  rw [Measure.restrict_map rescale_measurable ((estimate_measurable row₀ V₀) m),
    Measure.restrict_congr_set eq,← Measure.prod_restrict,Measure.restrict_univ]

include le in
theorem hahn_mixture (h : IsHahnDecomposition ρ₀ (ν + ν) S) :
    IsHahnDecomposition R (mix(ν) + mix(ν)) (observed ⁻¹' S) := by
  have e (B : Set ℝ≥0) (b : MeasurableSet B) :
      (mix(ν) + mix(ν)).restrict (observed ⁻¹' B) = mix(((ν + ν).restrict B)) := by
    rw [Measure.restrict_add,Measure.restrict_add,
      restrict_mixture ρ le b,Measure.add_prod,Measure.map_add _ _ rescale_measurable]
  have m := h.measurableSet
  refine ⟨(estimate_measurable row₀ V₀) m,?_,?_⟩
  · change Measure.restrict mix(ρ₀) _ ≤ _
    rw [e _ m,restrict_mixture ρ le_rfl m]
    exact Measure.map_mono (Measure.prod_mono h.le_on le_rfl) rescale_measurable
  change _ ≤ Measure.restrict mix(ρ₀) _
  rw [← preimage_compl,e _ m.compl,restrict_mixture ρ le_rfl m.compl]
  exact Measure.map_mono (Measure.prod_mono h.ge_on_compl le_rfl) rescale_measurable

theorem best_event {Ω : Type*} [MeasurableSpace Ω] {α β : Measure Ω}
    [IsFiniteMeasure α] [IsFiniteMeasure β] {B : Set Ω} (h : IsHahnDecomposition α β B)
    {C : Set Ω} (c : MeasurableSet C) :
    α.real B - β.real B ≤ α.real C - β.real C := by
  have e {μ ν : Measure Ω} [IsFiniteMeasure ν] {Z : Set Ω}
      (d : μ.restrict Z ≤ ν.restrict Z) (U : Set Ω) (u : MeasurableSet U) (sub : U ⊆ Z) :
      μ.real U ≤ ν.real U := by
    have t := Measure.le_iff.mp d U u
    rw [Measure.restrict_apply u,Measure.restrict_apply u,inter_eq_self_of_subset_left sub] at t
    exact ENNReal.toReal_mono (measure_ne_top _ _) t
  have b := h.measurableSet
  have u := e h.le_on (B \ C) (b.diff c) sdiff_subset
  have v := e h.ge_on_compl (C \ B) (c.diff b) (fun _ r => r.2)
  have p := measureReal_inter_add_sdiff (μ := α) (s := C) b
  have q := measureReal_inter_add_sdiff (μ := β) (s := C) b
  rw [inter_comm] at p q
  linarith only [p,q,u,v,measureReal_inter_add_sdiff (μ := α) (s := B) c,
    measureReal_inter_add_sdiff (μ := β) (s := B) c]

end HeightGeometry.Frame
