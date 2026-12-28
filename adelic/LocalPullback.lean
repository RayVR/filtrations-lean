import RamificationCost
import New.ModP.ParabolicBundle.LocalParabolicDegree

/-!
# Exact pullback of the local parabolic degree

Let m be the exact multiplicity of a rational map at a point.
When the weight is multiplied by m, the local degree of the
pullback equals m times the original local degree. There is
no finiteness requirement on the global degree.
-/

noncomputable section
open ParabolicBundle RankModule CatZeroCone CatZeroCone.Ultralimit RealFiltration
open WeightCone LimitBundleFiltration BundleFiltration MetricLatticeHom Filter
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {X : Type*} [CatZeroCone X] [WeightCone K M X]
  {φ : RationalMap K} {s : OnePoint K} {m : ℕ}

/-- The pullback law at exact multiplicity holds for every
weight and every limit bundle filtration. -/
theorem local_pullback (exactOrder : φ.multiplicity s (φ s) = m)
    (z : X) (Ω : LimitBundleFiltration X) :
    localParabolicDegree s ((m : ℝ≥0) • z) (Ω.pullback φ) =
      m * localParabolicDegree (φ s) z Ω := by
  obtain ⟨w,R,model⟩ := exists_isIntegralApproximation z
  have scaled : Represents _ (toUltralimit ((m : ℝ≥0) • z)) :=
    (isConeEmbedding_toUltralimit X).map_smul m z ▸ (model.natCast_smul m).represents
  have lim := (tendsto_localDegree_div_scale (φ s) model.represents Ω.represents_out).const_mul
    (m : ℝ)
  refine tendsto_nhds_unique (tendsto_localDegree_div_scale s scaled
    (represents_mapUltralimit (Subbundle.pullback φ) Ω.represents_out)) (lim.congr' ?_)
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [ramified_local_degree (model.hasIntegerJumps k) exactOrder,mul_div_assoc]

/-- In particular a simple preimage preserves the complete
local response, even if the other preimages are unknown. -/
theorem simple_pullback (order : φ.multiplicity s (φ s) = 1)
    (z : X) (Ω : LimitBundleFiltration X) :
    localParabolicDegree s z (Ω.pullback φ) = localParabolicDegree (φ s) z Ω := by
  simpa using local_pullback (m := 1) (by simpa using order) z Ω

end JetGeometry
