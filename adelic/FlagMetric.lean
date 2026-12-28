import FlagAction
import ExactScale

/-!
# The finite field flag metric inside a Gaussian model

Each change of basis preserves the map on the overlap.
Distances on a common apartment are Euclidean distances
times the square root of the logarithm of the field size.
Two flags always have such an apartment.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Module RankModule MetricLattice
  RealFiltration CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Flags

variable {k V K : Type} [Field k] [AddCommGroup V] [Module k V] [Field K]
  {S : Finset Site}
  (e : ∀ i : S, Discrete.Symbol i.val ≃ k)
  (α : Pattern S ≃ (V →ₗ[k] k))
  [Fintype k]
  (G : GaussianModel K)
  (exactNorm : ∀ (g : LocalPerm) (ξ : Site →₀ ℝ),
    ‖G.filtration (g • ofCoeffs ξ)‖^2 = siteVariance ξ)
  (b : Basis S k V)

omit [Field k] in
include e in
theorem symbol_card (i : S) : (i.val.1 : ℕ) = Fintype.card k := by
  have h := Fintype.card_congr (e i)
  unfold Discrete.Symbol at h
  rwa [ZMod.card] at h

include exactNorm

theorem point_norm (x : S → ℝ) :
    ‖point e α G (flag b x)‖ ^ 2 = (∑ i : S, x i ^ 2) * Real.log (Fintype.card k) := by
  rw [point,profile_flag,exactNorm,weights_var (symbol_card e)]

theorem point_dist_sq (x y : S → ℝ) :
    dist (point e α G (flag b x)) (point e α G (flag b y)) ^ 2 =
      (∑ i : S, (x i - y i)^2) * Real.log (Fintype.card k) := by
  rw [point_distance,point_norm e α G exactNorm]
  rfl

theorem point_inner (x y : S → ℝ) :
    ⟪point e α G (flag b x), point e α G (flag b y)⟫ =
      (∑ i : S, x i * y i) * Real.log (Fintype.card k) := by
  rw [inner_def,point_dist_sq e α G exactNorm,point_norm e α G exactNorm,
    point_norm e α G exactNorm,← add_mul,← sub_mul,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  have eq : ∀ i, x i ^ 2 + y i ^ 2 - (x i - y i) ^ 2 = 2*(x i*y i) := fun _ => by ring
  simp_rw [eq]
  rw [← Finset.mul_sum]
  ring

theorem point_injective : Function.Injective (point e α G) := by
  intro F F' eq
  obtain ⟨a,x,y,rfl,rfl⟩ := common F F'
  have z := point_dist_sq e α G exactNorm a x y
  have pos : 0 < Real.log (Fintype.card k) := Real.log_pos
    (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  rw [eq,dist_self,zero_pow (by decide : 2 ≠ 0),eq_comm,mul_eq_zero,
    or_iff_left pos.ne',Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at z
  have same : x = y := funext fun i =>
    sub_eq_zero.mp (sq_eq_zero_iff.mp (z i (Finset.mem_univ _)))
  rw [same]

omit exactNorm in
theorem law_from_mean
    {μ : (Gaussian.RankFamily K → ℝ) →ₗ[ℝ] ℝ}
    (lim : (Gaussian.RankFamily.smallScaleFilter K).IsGeneralizedLimit μ)
    (sym : ∀ c : Discrete.UnitPair, ∀ f, (Gaussian.RankFamily.smallScaleFilter K).BoundedAtFilter f →
      μ (f ∘ Gaussian.RankFamily.rotate c) = μ f)
    (g : LocalPerm) (ξ : Site →₀ ℝ) :
    ‖(Gaussian.RankFamily.gaussianMeanSlope lim sym).model.filtration (g • ofCoeffs ξ)‖^2 =
      siteVariance ξ :=
  Edge.model_variance g ξ lim sym

end HeightGeometry.Flags
