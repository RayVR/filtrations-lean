import MixedProjection

/-!
# The complete joint law of a frame in every adelic model

One probability law of mean one suffices for all finite
lists of linear scores. First draw a variance from that law.
Then multiply all the standard site normals by its square root.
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
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (A.M.Sub Unit)} {E : A.M.Sub Unit → Set Ω}
  (h : Law D P E) (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
  (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "r(" ξ ")" => FlatLaw.read E (GaussianModel.filtration G (ofCoeffs ξ))
local notation "Vec" => (Site →₀ ℝ)
local notation "M(" ξ "," ω ")" => (scale(ω) * lin(ξ,ω))
include h inside

theorem joint_mixture
    (normal : ∀ ξ : Vec, IdentDistrib r(ξ) (fun ω : Samples => M(ξ,ω)) P μ(ρ))
    {I : Type} [Fintype I] (ξ : I → Vec) :
    IdentDistrib (fun ω i => r(ξ i) ω) (fun ω : Samples => fun i => M(ξ i,ω)) P μ(ρ) := by
  have m : Measurable (fun ω i => r(ξ i) ω) := Measurable.of_eval fun _ => h.measurable _
  have t : Measurable (fun ω : Samples => fun i => M(ξ i,ω)) :=
    Measurable.of_eval fun i => mixed_measurable (ξ i)
  refine ⟨m.aemeasurable,t.aemeasurable,Joins.joint_distribution m t fun x => ?_⟩
  let y := ∑ j, x j • ξ j
  rw [← Measure.map_congr (Tower.read_dot A inside h ξ x),(normal y).map_eq]
  apply Measure.map_congr
  refine Eventually.of_forall fun ω => ?_
  simp only [y,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

include top bot in
theorem mixed_scores :
    ∃ ρ : ProbabilityMeasure ℝ≥0, Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ ∧
      (∫ v : ℝ≥0, (v:ℝ) ∂ρ) = 1 ∧ ∀ {I : Type} [Fintype I] (ξ : I → Vec),
      IdentDistrib (fun ω i => r(ξ i) ω)
        (fun ω : Samples => fun i => M(ξ i,ω)) P μ(ρ) := by
  obtain ⟨ρ,i,s,e⟩ := score_mixture A h inside top bot
  exact ⟨ρ,i,s,fun ξ => joint_mixture ρ A h inside
    (fun x => (e x).trans (mixed_projection ρ x)) ξ⟩

end HeightGeometry.Frame
