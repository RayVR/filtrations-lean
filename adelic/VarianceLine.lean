import OverlapIntegral
import ShearUnique

/-!
# Quadratic dependence on the interpolation parameter

The curvature along the line through two coefficient
vectors is the variance of their difference.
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


/-- The variance of the difference of two profiles in the same frame. -/
def qdiff (ξ η : Site →₀ ℝ) : ℝ≥0 := ⟨siteVariance (ξ-η),siteVariance_nonneg⟩

theorem quadratic (sum : a+b=1) :
    siteVariance (a • ξ+b • η) =
      a*siteVariance ξ+b*siteVariance η-a*b*siteVariance (ξ-η) := by
  classical
  let s := ξ.support ∪ η.support
  have mix : (a • ξ+b • η).support ⊆ s :=
    Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
  have rep (w : Site →₀ ℝ) (le : w.support ⊆ s) :
      siteVariance w = ∑ n ∈ s, (w n)^2 * log (n.1:ℕ) :=
    w.sum_of_support_subset le _ (by simp)
  rw [rep _ mix,rep ξ Finset.subset_union_left,rep η Finset.subset_union_right,
    rep (ξ-η) Finsupp.support_sub,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.sub_apply,smul_eq_mul]
  rw [show b=1-a by linarith only [sum]]
  ring

theorem pair_bounds :
    BoundedByEntries (fun u v => overlap N g (ξ,u) (η,v))
      (siteVariance ξ/2) (siteVariance η/2) := by
  refine ⟨overlap_continuous N g ξ η continuous_fst continuous_snd,fun u v => ?_⟩
  have h := overlap_bounds N g (ξ,u) (η,v)
  exact ⟨h.1,le_min (overlap_le N g _ _) h.2⟩

end HeightGeometry.Edge
