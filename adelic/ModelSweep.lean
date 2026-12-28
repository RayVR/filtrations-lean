import ClosedRanks
import ExactScale

/-!
# Recovery in the Gaussian model used for the mean slope

The model has the same scale as its log volume.
Read a column at the threshold minus its shift.
-/

noncomputable section
open MeasureTheory Filter Discrete Discrete.PartitionProfile ValuedModule
  Gaussian Gaussian.RankFamily RankModule Matrix MetricLattice Topology
open scoped NNReal

namespace HeightGeometry.Windows
variable {I R K : Type} [Fintype I] [Fintype R] [Field K]
  (A : Matrix R I K) (p : I → Label)
  {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => gaussianMeanSlope lim sym

def modelRank (M : GaussianModel K) (A : Matrix R I K) (p : I → Label) (t : ℝ) :=
  dim ((Sub.box fun i => (M.filtration (p i).1).step (t-(p i).2)).map A)

theorem model_rank_eq (t : ℝ) :
    modelRank (W).model A p t = profile (W) A p t := by
  unfold profile cutRank sections modelRank
  rw [← GaussianLogVolume.dim_span_step]
  suffices h : ∀ i, ((W).model.filtration (p i).1).step (t-(p i).2) =
      (W).stepInClosure (((-t) +ᵥ p) i) from
    congrArg (fun U => dim ((Sub.box U).map A)) (funext h)
  intro i
  change (W).stepInClosure ((W).normalizingFactor • (p i).1,-(t-(p i).2)) =
    (W).stepInClosure ((-t) +ᵥ p i)
  rw [Edge.scale_one,one_smul,Label.vadd_def]
  ring_nf

theorem model_coarea (onto : Function.Surjective A.mulVec) :
    Integrable (centered (Fintype.card R) (modelRank (W).model A p)) ∧
      (∫ t, centered (Fintype.card R) (modelRank (W).model A p) t) = (W).vol A p := by
  rw [funext (model_rank_eq A p lim sym)]
  exact coarea A (W) p onto

theorem model_rank_from_price [DecidableEq R] (t : ℝ) :
    Tendsto (fun s => (excess (W) A p s - excess (W) A p t)/(t-s))
      (𝓝[<] t) (𝓝 (modelRank (W).model A p t)) := by
  rw [model_rank_eq]
  exact rank_from_price A (W) p t

end HeightGeometry.Windows
