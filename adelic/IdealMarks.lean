import MarkedLattice
import IntegralHeight

/-!
# Ideal norms in a single space of subspaces of rank one half

Mark the unit ideal as reference. All logarithmic ideal
norms divided by the field degree are values of the same
function of distance to this reference.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter Module NumberField
  RankModule RealFiltration CatZeroCone MetricLattice Topology
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Marks
open Observations Powers
variable {L K : Type} [Field L] [NumberField L] [Field K]
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)

theorem ideals (L : Type) [Field L] [NumberField L] :
    ∃ C : Ideal (𝓞 L) → (W).M.Sub Unit, ∀ I : Ideal (𝓞 L), I ≠ ⊥ →
      dim (C I) = 1/2 ∧ reading (C ⊤) (C I) = Real.log (Ideal.absNorm I) / (finrank ℚ L : ℝ) := by
  let b := NumberField.RingOfIntegers.basis L
  obtain ⟨p,hp⟩ := table (b.prod b)
  refine ⟨fun I => mark lim sym p I.toAddSubgroup,fun I ne => ?_⟩
  have _ : I.toAddSubgroup.FiniteIndex := by
    refine ⟨?_⟩
    rw [← Ideal.absNorm_eq_index]
    exact fun e => ne (Ideal.absNorm_eq_zero_iff.mp e)
  refine ⟨half b lim sym hp I.toAddSubgroup,?_⟩
  rw [Ideal.absNorm_eq_index,← NumberField.RingOfIntegers.rank L,finrank_eq_card_basis b]
  exact index b lim sym hp I.toAddSubgroup

end HeightGeometry.Marks
