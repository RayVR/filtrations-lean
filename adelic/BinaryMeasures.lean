import TraceLaw
import ZeroScore

/-!
# One binary coordinate distinguishes finite mixtures

The projection law holds for all finite measures. In
particular the equality test works for finite sums of
traces and for restrictions to fixed subspaces.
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

theorem trace_projection (ν : Measure ℝ≥0) (ξ : Vec) :
    Measure.map val₀(ξ) mix(ν) = Measure.map (fun z => q(ξ) * z) M(ν) := by
  let y := fun z : ℝ => q(ξ) * z
  have mx : Measurable val₀(ξ) :=
    Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
  have my : Measurable y := measurable_const.mul measurable_id
  have e : Measure.map y N = Measure.map val₀(ξ) γ := by
    unfold y
    rw [gaussianReal_map_const_mul,mul_zero,mul_one,SiteLaw.projection]
    congr 1
    exact NNReal.eq (Real.sq_sqrt siteVariance_nonneg)
  have f : (ν.prod N).map (Prod.map id y) = (ν.prod γ).map (Prod.map id val₀(ξ)) := by
    rw [← Measure.map_prod_map _ _ measurable_id my,← Measure.map_prod_map _ _ measurable_id mx,e]
  have g := congrArg (fun σ : Measure (ℝ≥0 × ℝ) => σ.map sample) f
  simp only [Measure.map_map sample_measurable (measurable_id.prodMap my),
    Measure.map_map sample_measurable (measurable_id.prodMap mx)] at g
  have r : y ∘ sample = sample ∘ Prod.map id y := by
    funext p
    exact mul_left_comm _ _ _
  have s : val₀(ξ) ∘ rescale = sample ∘ Prod.map id val₀(ξ) := by
    funext p
    change Finsupp.linearCombination ℝ (rescale p) ξ = scale(p) * lin(ξ,p)
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,rescale,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [Measure.map_map mx rescale_measurable,Measure.map_map my sample_measurable,r,s,g]

theorem trace_standard (ν : Measure ℝ≥0) : Measure.map val₀(std) mix(ν) = M(ν) := by
  rw [trace_projection,Scales.bit_variance,Real.sqrt_one]
  simpa only [one_mul] using! (Measure.map_id (μ := M(ν)))

theorem binary_measures {ν η : Measure ℝ≥0} [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (eq : ∀ a : ℝ, Measure.real mix(ν) profile(std,a) = Measure.real mix(η) profile(std,a)) :
    mix(ν) = mix(η) := by
  have e : Measure.map val₀(std) mix(ν) = Measure.map val₀(std) mix(η) := by
    apply Measure.ext_of_Ici
    intro a
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [Measure.map_apply Tower.measurable_std measurableSet_Ici,
      Measure.map_apply Tower.measurable_std measurableSet_Ici]
    exact eq a
  rw [trace_standard,trace_standard] at e
  apply by_linear_tests
  intro ξ
  rw [trace_projection,trace_projection,e]

end HeightGeometry.Frame
