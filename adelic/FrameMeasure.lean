import MixedScores

/-!
# Existence and uniqueness of the probability law of a frame

The one-dimensional tests determine the law on the whole product.
The representing measure is a scale mixture.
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
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
open Gaussian RankModule
local notation "Vec" => (Site →₀ ℝ)
local notation "Sites" => (Site → ℝ)
local notation "bit" => ((2,0) : Site)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)

def rescale (ω : Samples) (i : Site) : ℝ := scale(ω) * ω.2 i

theorem rescale_measurable : Measurable rescale :=
  Measurable.of_eval fun i => (measurable_fst.coe_nnreal_real.sqrt).mul
    ((measurable_pi_apply i).comp measurable_snd)

def rescaled : ProbabilityMeasure Sites :=
  ⟨(μ(ρ)).map rescale,⟨by rw [Measure.map_apply rescale_measurable
    MeasurableSet.univ, Set.preimage_univ,measure_univ]⟩⟩

theorem project (ξ : Vec) :
    (rescaled ρ : Measure Sites).map (fun ω => Finsupp.linearCombination ℝ ω ξ) =
      (μ(ρ)).map (fun ω : Samples => scale(ω) * lin(ξ,ω)) := by
  have m : Measurable (fun ω : Sites => Finsupp.linearCombination ℝ ω ξ) :=
    Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
  change ((μ(ρ)).map rescale).map _ = _
  rw [Measure.map_map m rescale_measurable]
  apply Measure.map_congr
  refine Eventually.of_forall fun ω => ?_
  simp only [comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,
    rescale,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem frame_exists :
    ∃ ρ : ProbabilityMeasure ℝ≥0, Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ ∧
      (∫ v : ℝ≥0, (v:ℝ) ∂ρ) = 1 ∧ Tower.FrameLaw A (rescaled ρ) := by
  obtain ⟨Ω,m,P,D,E,h,t,b,all⟩ := flat_law A.toGaussianModel
  obtain ⟨ρ,i,e,law⟩ := score_mixture A h all t b
  refine ⟨ρ,i,e,fun ξ a => ?_⟩
  rw [project,← ((law ξ).trans (mixed_projection ρ ξ)).map_eq,
    Measure.real_def, Measure.map_apply (h.measurable _) measurableSet_Ici]
  exact (h.tail_mass (all ξ) (one A.toGaussianModel) a).symm

theorem frame_unique {ν ξ : ProbabilityMeasure Sites}
    (n : Tower.FrameLaw A ν) (x : Tower.FrameLaw A ξ) : ν = ξ := by
  obtain ⟨Ω,m,P,D,E,h,t,b,all⟩ := flat_law A.toGaussianModel
  apply ProbabilityMeasure.toMeasure_injective
  refine IsProjectiveLimit.unique (α := fun _ : Site => ℝ)
    (P := fun s => (ν : Measure Sites).map s.restrict) (fun _ => rfl) fun s => ?_
  let u := fun i : s => Finsupp.single i.val (1:ℝ)
  have e := (Tower.joint_scores A all h u x).symm.trans (Tower.joint_scores A all h u n)
  simpa only [u,Finsupp.linearCombination_single, one_smul] using! e.map_eq

theorem unique_frame : ∃! ν : ProbabilityMeasure Sites, Tower.FrameLaw A ν := by
  obtain ⟨ρ,_,_,h⟩ := frame_exists A
  exact ⟨rescaled ρ,h,fun _ h' => frame_unique A h' h⟩

end HeightGeometry.Frame
