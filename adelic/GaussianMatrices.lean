import GaussianRows
import FrameMatrices

/-!
# Every surjective matrix in one frame

The Gaussian mean on a field gives the expected maximum
basis weight. It is independent of the family of ranks
and the choice of invariant mean on this domain.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter NumberField IsDedekindDomain Discrete
  Discrete.PartitionProfile ValuedModule Tensor Gaussian Gaussian.GaussianRank
  Gaussian.RankFamily Real Topology MetricLattice ValuedLattice Matrix
open scoped NNReal House

namespace HeightGeometry.SiteLaw
open Lines Joins Columns Bases

variable {I R : Type} [Fintype I] [Fintype R]
  {K O : Type} [Field K] [Field O] (g : LocalPerm)
local notation "V" => ((Site →₀ ℝ) × ℝ)
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
  (N : RankFamily K → GaussianRank O)
  (rot : ∀ c i, N (RankFamily.rotate c i) = (N i).rotate c)
local notation "W" => meanDilationSlope N lim sym rot

theorem matrix_expect {A : Matrix R I O} (onto : Function.Surjective A.mulVec) (X : I → V) :
    (W).vol A (frame g ∘ X) =
      ∫ ω, best O (Columns.col A) (fun i => score ω (X i)) ∂law := by
  have values : Values ((W).lattice ∘ frame g) score law :=
    fun _ _ _ => join_expect g lim sym N rot
  exact (matrix_of_joins (W) g onto integrable_score values X).2

theorem field_value {A : Matrix R I K} (onto : Function.Surjective A.mulVec) (X : I → V) :
    (gaussianMeanSlope lim sym).vol A (frame g ∘ X) =
      ∫ ω, best K (Columns.col A) (fun i => score ω (X i)) ∂law :=
  matrix_expect g lim sym (fun i => i.rank) (fun _ _ => rfl) onto X

end HeightGeometry.SiteLaw
