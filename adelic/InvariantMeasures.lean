import BlockAverages

/-!
# Invariant finite measures on a frame

A measure absolutely continuous with respect to the frame
law has no other invariant parameter. Its variance marginal
determines the measure on the entire frame.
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

variable {ν : Measure Sites} [IsFiniteMeasure ν]
  (stable : ∀ i : ℕ, ν.map block(i) = ν)

theorem frequency_bound (n : ℕ) (x : Sites) : ‖freq(B,n,x)‖ ≤ 1 := by
  by_cases z : n = 0
  · simp [z]
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
    inv_mul_le_iff₀ (by positivity : (0:ℝ) < n),mul_one]
  refine (norm_sum_le _ _).trans ?_
  have a (i : ℕ) : ‖hit(B,i) x‖ ≤ 1 := by
    simp only [Set.indicator]
    split <;> simp
  exact (Finset.sum_le_sum (fun i _ => a i)).trans (by simp)

include mb stable in
theorem frequency_mean {n : ℕ} (pos : 0 < n) :
    (∫ x, freq(B,n,x) ∂ν) = ν.real B := by
  have k (i : ℕ) : (∫ x, hit(B,i) x ∂ν) = ν.real B := by
    rw [integral_indicator_one ((block_measurable i) mb),Measure.real_def,
      ← Measure.map_apply (block_measurable i) mb,stable,Measure.real_def]
  have hint (i : ℕ) (_ : i ∈ Finset.range n) : Integrable hit(B,i) ν :=
    (integrable_const (1:ℝ)).indicator ((block_measurable i) mb)
  rw [integral_const_mul,integral_finsetSum _ hint]
  simp only [k, Finset.sum_const, Finset.card_range,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul]

include stable in
theorem invariant_measure (cont : ν ≪ (rescaled ρ : Measure Sites)) :
    ν = ((ν.map observed).prod γ).map rescale := by
  ext B mb
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have t := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1:ℝ))
    (F := fun n x => freq(B,n,x)) (f := response(B) ∘ observed)
    (fun n => (frequency_measurable mb n).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall (frequency_bound n))
    (cont.ae_le (frequency_mixture ρ mb))
  have eq : (∫ x, response(B) (observed x) ∂ν) = ν.real B :=
    tendsto_nhds_unique t (tendsto_const_nhds.congr'
      ((eventually_gt_atTop 0).mono fun _ n => (frequency_mean mb stable n).symm))
  have a (v : ℝ≥0) : MeasurableSet slice(B,v) :=
    measurable_prodMk_left (rescale_measurable mb)
  change ν.real B = Measure.real _ B
  rw [← eq,← integral_map (estimate_measurable row₀ V₀).aemeasurable
    (response_measurable mb).aestronglyMeasurable,
    Measure.real_def,Measure.map_apply rescale_measurable mb,
    ← Measure.real_def,← integral_indicator_one (rescale_measurable mb)]
  erw [integral_prod _ ((integrable_const (1:ℝ)).indicator (rescale_measurable mb))]
  exact integral_congr_ae (Eventually.of_forall fun v => by
    simpa only [Set.indicator,mem_preimage,Pi.one_apply] using! (integral_indicator_one
      (μ := γ) (a v)).symm)

end HeightGeometry.Frame
