import ObservationFrame

/-!
# Two observations in one frame

For two sets of sites, the pairing of the corresponding
blocks is the logarithm of the number of common patterns.
Their cone sum is the sum for the union and intersection.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Observations
variable {A B C : Type} {X : SampleSpace → A} {Y : SampleSpace → B}
  {Z : SampleSpace → C} {I J : Finset Site} {g : LocalPerm}

variable {K : Type} [Field K]
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)
local notation "Vec" => (Site →₀ ℝ)

theorem axis_sub (I : Finset Site) : (axis I).support ⊆ I :=
  Finsupp.support_indicator_subset I _

theorem axis_sum (I J : Finset Site) :
    axis I + axis J = axis (I ∩ J) + axis (I ∪ J) := by
  ext i
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;>
    simp [axis,Finsupp.indicator_apply,hi,hj]

theorem var_sum (I J : Finset Site) :
    siteVariance (axis I + axis J) =
      siteVariance (axis I) + siteVariance (axis J) + 2 * siteVariance (axis (I ∩ J)) := by
  have expand (x : Vec) (sub : x.support ⊆ I ∪ J) :
      siteVariance x = ∑ i ∈ I ∪ J, x i ^ 2 * Real.log (i.1 : ℕ) :=
    Finsupp.sum_of_support_subset _ sub _ (by simp)
  have both : (axis I + axis J).support ⊆ I ∪ J :=
    Finsupp.support_add.trans (Finset.union_subset_union (axis_sub I) (axis_sub J))
  rw [expand _ both,expand _ ((axis_sub I).trans Finset.subset_union_left),
    expand _ ((axis_sub J).trans Finset.subset_union_right),
    expand _ ((axis_sub _).trans (Finset.inter_subset_left.trans Finset.subset_union_left)),
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;>
    simp [axis,Finsupp.indicator_apply,hi,hj]
  ring

theorem overlap (g : LocalPerm) (I J : Finset Site) :
    ⟪frame lim sym g (axis I),frame lim sym g (axis J)⟫ = Real.log (Nat.card (Pattern (I ∩ J))) := by
  have v (ξ : Vec) : ‖frame lim sym g ξ‖ ^ 2 = siteVariance ξ := Edge.model_variance g ξ lim sym
  have z := norm_coneAdd_sq (frame lim sym g (axis I)) (frame lim sym g (axis J))
  rw [← frame_add,v,v,v,var_sum,axis_val (I ∩ J)] at z
  linarith only [z]

theorem block_angle (g : LocalPerm) (I J : Finset Site)
    (i : 0 < ‖frame lim sym g (axis I)‖) (j : 0 < ‖frame lim sym g (axis J)‖) :
    ⟪frame lim sym g (axis I),frame lim sym g (axis J)⟫ =
      ‖frame lim sym g (axis I)‖ * ‖frame lim sym g (axis J)‖ *
      Real.cos (Real.pi * dist ((frame lim sym g (axis I)).step 0)
        ((frame lim sym g (axis J)).step 0)) :=
  Angles.pairing (frame lim sym g) (frame_add lim sym g) (frame_scale lim sym g)
    (Frame.one (W)) (frame_tail lim sym g) i j

end HeightGeometry.Observations
