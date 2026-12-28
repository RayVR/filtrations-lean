import BoundedCounts

/-!
# Local image lengths commute with variance mixtures

The labels need not have a common frame. Take the limit of
the bounded counts for one fixed system at one fixed depth.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House

namespace HeightGeometry.Scales
variable {O : Type} [CommRing O] {I J : Type} [Fintype I] [Fintype J]
  (J₀ : ConvexLogVolume O) (p : Matrix I J O) (s : J → Label)
  {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
local notation "V" => ((Site →₀ ℝ) × ℝ)


open Gaussian.ConvexLogVolume PlaceModule MetricLattice ValuedLattice
variable (n : ℕ)
local notation "M₀" => (averageConvex J₀ small avg)
local notation "at₀(" H "," t ")" =>
  (PlaceModule.ball (ConvexLogVolume.placeModule H) t)
local notation "conv(" H "," s "," c ")" =>
  (at₀(H,0) J ⊓ Sub.box (ConvexLogVolume.lattice H ∘ (c • s)))
local notation "levels(" H "," s ")" =>
  (Sub.box (fun j => ConvexLogVolume.step H (s j)))
local notation "dim₀(" H "," p "," s "," c ")" =>
  (Sub.conditions conv(H,s,c) p (at₀(H,(n:ℤ)) I))
local notation "dim₁(" H "," p "," s ")" =>
  (Sub.conditions (Subtype.val levels(H,s) n) p (at₀(H,(n:ℤ)) I))

local notation "cap₀(" I "," n ")" => (fun _ : I => ((0,-(n:ℝ)) : Label))
local notation "post(" H "," p "," s ")" =>
  (LogVolume.vol (ConvexLogVolume.toLogVolume H) (Matrix.bordered p) (Sum.elim 0 s) -
    ∑ j, Prod.snd (s j))
variable (c : ℝ≥0)

theorem after_integrable (ρ : ProbabilityMeasure ℝ≥0) :
    Integrable (fun v => dim₁(J₀,p,(path s v))) ρ := by
  have m := aestronglyMeasurable_of_tendsto_ae (μ := (ρ : Measure ℝ≥0)) atTop
    (fun k : ℕ => (before_path J₀ p s n k).aestronglyMeasurable)
    (Eventually.of_forall fun v => count_limit J₀ p (path s v) n)
  refine Integrable.of_bound m (n * (Fintype.card I:ℝ)) ?_
  exact Eventually.of_forall fun v => le_of_tendsto' (count_limit J₀ p (path s v) n).norm
    fun k => before_bound J₀ p (path s v) n k

include small avg in
theorem after_averaged :
    dim₁(M₀,p,s) = ∫ v, dim₁(J₀,p,(path s v)) ∂ρ := by
  have h := count_limit M₀ p s n
  simp_rw [before_averaged] at h
  exact tendsto_nhds_unique h (tendsto_integral_of_dominated_convergence
    (fun _ => n * (Fintype.card I:ℝ))
    (fun k => (before_path J₀ p s n k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun v => before_bound J₀ p (path s v) n k)
    (Eventually.of_forall fun v => count_limit J₀ p (path s v) n))

end HeightGeometry.Scales
