import GraphIndex
import IndexPairing

/-!
# Integral determinants from angles of rank one half

All the operators on a fixed free lattice use one table.
The ambient Gaussian model can be over a different field.
At a common level all the associated points have the same
length. Their angles record the indices of the differences.
-/

noncomputable section
open Function Module Set Discrete RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Graphs
open Observations
variable {Λ K : Type} [AddCommGroup Λ] [Field K]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ Λ)
  (A B : Λ →ₗ[ℤ] Λ)
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)
variable {p : AddSubgroup (Λ × Λ) → PartitionProfile} (hp : Compatible p)

def cut (p : AddSubgroup (Λ × Λ) → PartitionProfile) (n : ℕ) (A : Λ →ₗ[ℤ] Λ) :
    (W).M.Sub Unit := ((W).filtration (p (atLevel A n))).step 0

include b
variable [Nonempty ι]

private theorem large {n : ℕ} (hn : 1 < n) : 1 < (atLevel A n).index := by
  rw [level_index b A _ (Nat.zero_lt_of_lt hn)]
  exact one_lt_pow₀ hn Fintype.card_pos.ne'

include hp

theorem cut_half {n : ℕ} (hn : 1 < n) :
    dim (cut lim sym p n A) = 1/2 := by
  have _ := level_finite b A _ (Nat.zero_lt_of_lt hn)
  exact index_half lim sym hp _ (large b A hn)

theorem level_angle {n : ℕ} (hn : 1 < n) :
    (Fintype.card ι : ℝ) * Real.log n *
        Real.cos (Real.pi * dist (cut lim sym p n A) (cut lim sym p n B)) =
      Real.log (atLevel A n ⊔ atLevel B n).index := by
  have pos := Nat.zero_lt_of_lt hn
  have _ := level_finite b A n pos
  have _ := level_finite b B n pos
  have eq := index_angle lim sym hp _ _ (large b A hn) (large b B hn)
  rw [level_index b A n pos,level_index b B n pos,
    Real.mul_self_sqrt (Real.log_natCast_nonneg _),Nat.cast_pow,Real.log_pow] at eq
  exact eq.symm

theorem determinant_angle {n : ℕ} (hn : 1 < n) (h : LinearMap.det (B-A) ≠ 0)
    (dvd : (LinearMap.det (B-A)).natAbs ∣ n) :
    (Fintype.card ι : ℝ) * Real.log n *
        Real.cos (Real.pi * dist (cut lim sym p n A) (cut lim sym p n B)) =
      Real.log (LinearMap.det (B-A)).natAbs := by
  rw [level_angle b A B lim sym hp hn,determinant b A B h dvd]

end HeightGeometry.Graphs
