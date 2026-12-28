import GaussianMatrices
import CutIntegral

/-!
# The code cut formula in the field model

For any real offsets, the two opposite log volumes
sum to the expected integral of the state dimension.
The coefficients at each site have variance log q.
Multiply by log q for an alphabet of size q to convert
a state dimension to the logarithm of its cardinality.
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

include lim sym N rot g in
theorem best_integrable {A : Matrix R I O} (onto : Function.Surjective A.mulVec)
    (X : I → V) :
    Integrable (fun ω => best O (Columns.col A) (fun i => score ω (X i))) law := by
  have values : Values ((W).lattice ∘ frame g) score law :=
    fun _ _ _ => join_expect g lim sym N rot
  exact (matrix_of_joins (W) g onto integrable_score values X).1

theorem opposite_cuts {A : Matrix R I O} (onto : Function.Surjective A.mulVec) (X : I → V) :
    (W).vol A (frame g ∘ X) + (W).vol A (frame g ∘ (-X)) =
      ∫ ω, (∫ t, width O (Columns.col A) (fun i => score ω (X i)) t) ∂law := by
  rw [matrix_expect g lim sym N rot onto X,matrix_expect g lim sym N rot onto (-X)]
  rw [← integral_add (best_integrable g lim sym N rot onto X)
    (best_integrable g lim sym N rot onto (-X))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [(cut_integral O (Columns.col A) (fun i => score ω (X i))).2]
  simp only [Pi.neg_apply,map_neg]
  rfl

end HeightGeometry.SiteLaw
