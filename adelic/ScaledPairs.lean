import PairLimit
import PairRank

/-!
# First variation of the pair rank

Even if the rank varies at each scale, one ordinary limit
determines the slope. Its value depends only on the shifts
and the variance of the difference.
-/

noncomputable section
open Matrix Discrete Discrete.PartitionProfile Real Set Filter Topology
open scoped NNReal

namespace HeightGeometry.Edge

variable {O : Type} [CommRing O] (N : Gaussian.GaussianRank O)
open Gaussian

variable (g : LocalPerm)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "J" => (Unit ⊕ Unit)

open MeasureTheory Lines
variable (ξ η : Site →₀ ℝ) {a b : ℝ}

open ProbabilityTheory
local notation "q" => qdiff ξ η
local notation "A" => (siteVariance ξ/2-(q:ℝ)/2)
local notation "B" => (siteVariance η/2)


theorem q_scale (r : ℝ) :
    (qdiff (r • ξ) (r • η) : ℝ) = r^2*(q:ℝ) := by
  change siteVariance (r • ξ-r • η) = r^2*siteVariance (ξ-η)
  rw [← smul_sub,siteVariance_smul]

theorem gaussian_scale (r : ℝ) :
    (gaussianReal 0 q).map (fun z => r*z) =
      gaussianReal 0 (qdiff (r • ξ) (r • η)) := by
  rw [gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.eq
  exact (q_scale ξ η r).symm

theorem join_scaled (u v : ℝ) (r : ℝ) :
    joinC N g (r • ξ,r*u) (r • η,r*v) = tiltedPair q u v A B r := by
  rw [pair_formula,← gaussian_scale,integral_map (by fun_prop) (by fun_prop)]
  simp only [siteVariance_smul,q_scale]
  have h : r^2*siteVariance ξ/2-r^2*(q:ℝ)/2 = r^2*A := by ring
  rw [h,show r^2*siteVariance η/2 = r^2*B by ring]
  rfl

theorem scalar_limit {ι : Type*} {l : Filter ι} {δ : ι → ℝ≥0}
    (hd : Tendsto δ l (𝓝[>] 0)) :
    Tendsto (fun i => (δ i:ℝ)) l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [NNReal.coe_zero] using!
      (NNReal.continuous_coe.tendsto 0).comp (hd.mono_right nhdsWithin_le_nhds)
  filter_upwards [hd.eventually self_mem_nhdsWithin] with i hi
  exact show 0 < δ i from hi

theorem slope_limit {ι : Type*} {l : Filter ι} {δ : ι → ℝ≥0}
    (hd : Tendsto δ l (𝓝[>] 0)) (R : ι → GaussianRank O) (u v : ℝ) :
    Tendsto (fun i => (joinC (R i) g ((δ i:ℝ) • ξ,δ i*u) ((δ i:ℝ) • η,δ i*v)-1)/δ i)
      l (𝓝 (normalMax q u v)) := by
  simp_rw [join_scaled]
  exact (tilt_limit q u v A B).comp (scalar_limit hd)

end HeightGeometry.Edge
