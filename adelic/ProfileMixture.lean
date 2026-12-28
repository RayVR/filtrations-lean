import FrameLaw
import NormalMixture

/-!
# The law of every filtration in a Gaussian model

Every one-dimensional rank law is a scale mixture of
centered normal laws. The mean variance is the squared norm.
Only the axioms of a Gaussian model enter the proof.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set Discrete Discrete.PartitionProfile CatZeroCone RankModule
open scoped ENNReal NNReal RealInnerProductSpace

namespace HeightGeometry.Frame

open FlatLaw
variable {K : Type} [Field K] (G : GaussianModel K)
local notation "W" => G.M.Sub Unit
local notation "seed(" ξ ")" => G.filtration (ofCoeffs (ξ))
local notation "Vec" => (Site →₀ ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (G.M.Sub Unit)} {E : G.M.Sub Unit → Set Ω}
  (h : Law D P E) (inside : ∀ ξ : Site →₀ ℝ, (G.filtration (ofCoeffs ξ)).StepsIn D)
local notation "r(" ξ ")" => FlatLaw.read E (G.filtration (ofCoeffs (ξ)))
include h inside

open Mixture

theorem read_mixture (top : ⊤ ∈ D) (bot : ⊥ ∈ D) (ξ : Vec) :
    ∃ ρ : ProbabilityMeasure ℝ≥0, IdentDistrib r(ξ) sample P (joint ρ) ∧
      Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ ∧
      (∫ v : ℝ≥0, (v:ℝ) ∂ρ) = ‖seed(ξ)‖^2 := by
  have hdy : Dyadic P (fun i => r(copy ξ i)) r(ξ) := fun s _ n => dyadic G h inside ξ s n
  rw [← h.square (inside ξ) (one G) top bot]
  exact hdy.mixture (fun _ => h.measurable _) (h.measurable _)
    (h.integrable (inside ξ) (one G) top bot) (h.square_integrable (inside ξ) (one G) top bot)

omit h inside in
/-- Rank of every step as the mass of a closed half-line. -/
theorem profile_mixture (x : PartitionProfile) :
    ∃ ρ : ProbabilityMeasure ℝ≥0, Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ ∧
      (∫ v : ℝ≥0, (v:ℝ) ∂ρ) = ‖G.filtration x‖^2 ∧
      ∀ a : ℝ, dim ((G.filtration x).step a) = (joint ρ).real {p | a ≤ sample p} := by
  obtain ⟨g,ξ,rfl⟩ := x.exists_eq
  obtain ⟨Ω,m,P,D,E,h,top,bot,inside⟩ := flat_law G
  obtain ⟨ρ,d,i,v⟩ := read_mixture G h inside top bot ξ
  let σ := Symmetry.ofLocalPerm g
  rw [show g • ofCoeffs ξ = σ • ofCoeffs ξ from rfl,G.filtration_smul,RealFiltration.norm_map]
  refine ⟨ρ,i,v,fun a => ?_⟩
  rw [step_map]
  erw [(G.action σ).dim_app]
  change val ((seed(ξ)).step a) = _
  rw [← h.tail_mass (inside ξ) (one G)]
  have eq := congrArg (fun μ : Measure ℝ => μ (Ici a)) d.map_eq
  rw [Measure.map_apply (h.measurable _) measurableSet_Ici,
    Measure.map_apply sample_measurable measurableSet_Ici] at eq
  exact congrArg ENNReal.toReal eq

end HeightGeometry.Frame
