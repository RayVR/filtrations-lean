import IndexPairing
import CosineIndex

/-!
# Every finite index from a single fixed reference

Add the observation modulo two on a second copy of the
lattice. The reference uses this observation alone.
All the resulting steps have rank one half, including
the reference. Distance to the reference records the
logarithmic index per dimension.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter Module
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Marks
open Observations
variable {Λ K : Type} [AddCommGroup Λ] [Field K]
  {ι : Type} [Fintype ι] [Nonempty ι] (b : Basis ι ℤ Λ)
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)
variable {p : AddSubgroup (Λ × Λ) → PartitionProfile} (hp : Compatible p)

def doubled (H : AddSubgroup Λ) := H.prod (multiples Λ 2)

def mark (p : AddSubgroup (Λ × Λ) → PartitionProfile) (H : AddSubgroup Λ) :
    (W).M.Sub Unit := ((W).filtration (p (doubled H))).step 0

include b

omit [Nonempty ι] in
theorem doubled_index (H : AddSubgroup Λ) :
    (doubled H).index = H.index * 2 ^ Fintype.card ι := by
  rw [doubled,AddSubgroup.index_prod,multiples_index b _ (by decide)]

theorem large (H : AddSubgroup Λ) [H.FiniteIndex] : 1 < (doubled H).index := by
  have h := one_lt_pow₀ (show (1 : ℕ) < 2 by decide)
    (Fintype.card_pos (α := ι)).ne'
  rw [doubled_index b]
  exact h.trans_le (Nat.le_mul_of_pos_left _ AddSubgroup.index_pos)

theorem finite (H : AddSubgroup Λ) [H.FiniteIndex] : (doubled H).FiniteIndex :=
  ⟨(Nat.zero_lt_of_lt (large b H)).ne'⟩

include hp

theorem half (H : AddSubgroup Λ) [H.FiniteIndex] :
    dim (mark lim sym p H) = 1/2 := by
  have _ := finite b H
  exact index_half lim sym hp (doubled H) (large b H)

theorem index (H : AddSubgroup Λ) [H.FiniteIndex] :
    reading (mark lim sym p ⊤) (mark lim sym p H) =
      Real.log H.index / (Fintype.card ι : ℝ) := by
  have _ := finite b ⊤
  have _ := finite b H
  have le : doubled H ≤ doubled ⊤ := AddSubgroup.prod_mono_left _ le_top
  have pos : 0 < H.index := AddSubgroup.index_pos
  have eq := index_angle lim sym hp _ _ (large b ⊤) (large b H)
  rw [sup_eq_left.mpr le,doubled_index b,doubled_index b,AddSubgroup.index_top,
    one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul
      (Nat.cast_ne_zero.mpr pos.ne') (by positivity),Real.log_pow] at eq
  exact from_cosine _ _ (Nat.cast_pos.mpr Fintype.card_pos) (Real.log_natCast_nonneg _) eq

end HeightGeometry.Marks
