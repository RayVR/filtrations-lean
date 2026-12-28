import PowerHeights
import IdealMarks

/-!
# Projective height from a marked rank metric

Use one subspace for each nonzero ideal of the ring of
integers and one fixed reference, the unit ideal. This
table works for all projective dimensions. Each height
is the growth rate of distances transformed by a fixed
scalar function, with the coordinate ideal removed.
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

theorem projective_height (L : Type) [Field L] [NumberField L] :
    ∃ C : Ideal (𝓞 L) → (W).M.Sub Unit,
      (∀ I : Ideal (𝓞 L), I ≠ ⊥ → dim (C I) = 1/2) ∧
      ∀ (ι : Type) [Fintype ι] (x : ι → 𝓞 L), x ≠ 0 →
        Tendsto (fun n : ℕ =>
          reading (C ⊤) (C (Ideal.span {probe x n})) / n -
            reading (C ⊤) (C (Ideal.span (Set.range x))))
          atTop (𝓝 (absLogHeight (liftTuple x))) := by
  obtain ⟨C,all⟩ := ideals lim sym L
  refine ⟨C,fun I h => (all I h).1,?_⟩
  intro ι _ x hx
  have good : Ideal.span (Set.range x) ≠ ⊥ := fun h =>
    (index_pos x hx).ne' (Ideal.absNorm_eq_zero_iff.mpr h)
  refine (height_rate x hx).congr' ?_
  filter_upwards [eventual_ne x hx] with n hn
  rw [(all _ (mt Ideal.span_singleton_eq_bot.mp hn)).2,(all _ good).2]
  ring

end HeightGeometry.Marks
