import InfiniteBlocks

/-!
# Frequencies recover conditional probabilities

For any event in one frame, sample the event on disjoint
blocks of sites. The empirical frequency has a limit equal
to the Gaussian probability at the observed variance.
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

variable {B : Set Sites} (mb : MeasurableSet B)
local notation "slice(" B "," v ")" => (Prod.mk v ⁻¹' (rescale ⁻¹' B))
local notation "hit(" B "," i ")" => (Set.indicator (block(i) ⁻¹' B) (1 : Sites → ℝ))
local notation "freq(" B "," n "," x ")" => (((n:ℕ):ℝ)⁻¹ * ∑ i ∈ Finset.range n, hit(B,i) x)
local notation "response(" B ")" => (fun v : ℝ≥0 => Measure.real γ slice(B,v))

include mb

theorem hit_measurable (i : ℕ) : Measurable hit(B,i) :=
  measurable_const.indicator ((block_measurable i) mb)

theorem frequency_measurable (n : ℕ) : Measurable (fun x => freq(B,n,x)) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ => hit_measurable mb i)

theorem response_measurable : Measurable response(B) :=
  (measurable_measure_prodMk_left (ν := γ) (rescale_measurable mb)).ennreal_toReal

theorem frequency_gaussian : ∀ᵐ ω ∂γ,
    Tendsto (fun n => freq(B,n,ω)) atTop (𝓝 (Measure.real γ B)) := by
  have m := show Measurable (B.indicator (1 : Sites → ℝ)) from measurable_const.indicator mb
  have e (i : ℕ) : IdentDistrib hit(B,i) (B.indicator (1 : Sites → ℝ)) γ γ := by
    simpa only [Set.indicator_comp_right, comp_id] using! (block_law i).comp m
  have k : Pairwise (fun i j => IndepFun hit(B,i) hit(B,j) γ) := by
    intro i j ne
    simpa only [Set.indicator_comp_right] using! (blocks_independent ne).comp m m
  have a := strong_law_ae (μ := γ) (fun i => hit(B,i))
    ((e 0).integrable_iff.mpr ((integrable_const (1:ℝ)).indicator mb))
    k (fun i => (e i).trans (e 0).symm)
  rw [(e 0).integral_eq,integral_indicator_one mb] at a
  exact a

theorem frequency_mixture : ∀ᵐ ω ∂(rescaled ρ : Measure Sites),
    Tendsto (fun n => freq(B,n,ω)) atTop (𝓝 (response(B) (observed ω))) := by
  have m := (response_measurable mb).comp (estimate_measurable row₀ V₀)
  have s : MeasurableSet {ω : Sites | Tendsto (fun n => freq(B,n,ω)) atTop
      (𝓝 (response(B) (observed ω)))} := by
    have k := measurableSet_tendsto (l := atTop) (𝓝 (0:ℝ))
      (f := fun n ω => freq(B,n,ω) - response(B) (observed ω))
      (fun n => (frequency_measurable mb n).sub m)
    simpa only [tendsto_sub_nhds_zero_iff] using k
  change ∀ᵐ ω ∂(μ(ρ)).map rescale, _
  rw [ae_map_iff rescale_measurable.aemeasurable s]
  apply (Measure.ae_prod_iff_ae_ae (rescale_measurable s)).mpr
  have e := sample_variance ρ binary_injective (fun _ => rfl) binary_weight
  filter_upwards [(Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun ((estimate_measurable row₀ V₀).comp rescale_measurable)
      measurable_fst)).mp e] with v ev
  have b : MeasurableSet slice(B,v) := measurable_prodMk_left (rescale_measurable mb)
  filter_upwards [ev,frequency_gaussian b] with ω ew h
  change varianceOf V₀ (rescale (v,ω) ∘ row₀) = v at ew
  rw [ew]
  refine h.congr fun n => ?_
  exact congrArg ((n:ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => by
    simp only [Set.indicator,mem_preimage,Pi.one_apply]
    rfl)

end HeightGeometry.Frame
