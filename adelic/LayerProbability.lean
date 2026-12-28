import NormalStep
import PairVolume

/-!
# Read the dimension at depth one

A finite layer has value equal to a difference of pair
log volumes. Its limit gives the dimension of the ray,
with the full dimension subtracted.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter NumberField IsDedekindDomain Discrete
  Discrete.PartitionProfile ValuedModule Tensor Gaussian Gaussian.GaussianRank
  Gaussian.RankFamily Real Topology
open scoped NNReal House

namespace HeightGeometry.Edge
open Lines

variable {K O : Type} [Field K] [CommRing O] (g : LocalPerm) (ξ η : Site →₀ ℝ)

open RankModule MetricLattice PlaceModule


theorem pair_reading (W : ConvexLogVolume O) (p : Label) :
    Tendsto (fun n : ℕ =>
        1+(W.pairLogVolume ((n:ℝ≥0) • p) (-1)-W.pairLogVolume ((n:ℝ≥0) • p) 0))
      atTop (𝓝 (dim (W.step p))) := by
  have lim := ((continuous_val.tendsto _).comp ((W.tendsto_layers p).apply_nhds 1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have val1 : val (W.stepLattice p 1) = dim (W.step p)-1 := by
    simpa using! val_ray (W.step p) 1
  have e (n : ℕ) : val (W.layers ((n:ℝ≥0) • p) 1) =
      W.pairLogVolume ((n:ℝ≥0) • p) (-1)-W.pairLogVolume ((n:ℝ≥0) • p) 0 := by
    simp [ConvexLogVolume.layers,val_layer,ConvexLogVolume.val_lattice_sup_ball]
  have fin := lim.const_add 1
  simpa only [Function.comp_def,val1,e,add_sub_cancel] using! fin

theorem exact_step (W : ConvexLogVolume O)
    (law : ∀ (w : Site →₀ ℝ) (u v : ℝ), W.pairLogVolume (frame g (w,u)) v =
      normalMax ⟨siteVariance w,siteVariance_nonneg⟩ u v) (u : ℝ) :
    dim (W.step (frame g (ξ,u))) =
      (gaussianReal 0 ⟨siteVariance ξ,siteVariance_nonneg⟩).real {z | -u ≤ z} := by
  let q₀ : ℝ≥0 := ⟨siteVariance ξ,siteVariance_nonneg⟩
  have e (n : ℕ) (v : ℝ) : W.pairLogVolume ((n:ℝ≥0) • frame g (ξ,u)) v =
      normalMax (NNReal.mk ((n:ℝ)^2) (sq_nonneg _)*q₀) (n*u) v := by
    rw [← frame_smul]
    change W.pairLogVolume (frame g ((((n:ℝ≥0):ℝ)) • ξ,((n:ℝ≥0):ℝ)*u)) v = _
    rw [law,NNReal.coe_natCast]
    congr 1
    apply NNReal.eq
    exact siteVariance_smul (n:ℝ)
  have lim := pair_reading W (frame g (ξ,u))
  simp_rw [e] at lim
  exact tendsto_nhds_unique lim (layer_limit q₀ u)

variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
  (N : RankFamily K → GaussianRank O)
  (rot : ∀ c i, N (RankFamily.rotate c i) = (N i).rotate c)

/-- This applies at the generic place and at every finite place. -/
theorem step_from_rank (u : ℝ) :
    dim ((meanDilationSlope N lim sym rot).step (frame g (ξ,u))) =
      (gaussianReal 0 ⟨siteVariance ξ,siteVariance_nonneg⟩).real {z | -u ≤ z} :=
  exact_step g ξ _ (fun w => log_pair g w lim sym N rot) u

end HeightGeometry.Edge
