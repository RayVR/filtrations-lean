import IndexProduct
import PaddedKernel

/-!
# Scalar multiplication on every definable subspace

The local index is the order times the dimension.
The product formula therefore fixes the global cost.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J : Type} [Fintype I] [Fintype J]

variable {H : Type} [Fintype H] {U : A.M.Sub J}
open AdelicModel Tensor
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)

variable [DecidableEq J] {a : 𝓞 F}
local notation "c(" a ")" => (a • (1 : Matrix J J (𝓞 F)))

theorem scalar_on (ha : a ≠ 0) (U : A.M.Sub J) :
    U.map K(c(a)) = U := by
  rw [scalar_over_field,Sub.map_smul_of_isUnit
    (isUnit_iff_ne_zero.mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha)),Sub.map_one]

theorem scalar_length {n m : ℕ} [NeZero m] (ha : a ≠ 0) (e : divisor a v = n)
    (U : A.M.Sub J) (le : n ≤ m) :
    (L).truncatedIndex c(a) U m = (n:ℝ) * dim U := by
  rw [length_image,scalar_on A ha,scalar_layer A v ha e le,mul_sub,layer_length L U le]
  ring

theorem scalar_local (ha : a ≠ 0) (h : IsDefinableFrom A.steps U) :
    (L).index c(a) U = (divisor a v:ℝ) * dim U := by
  obtain ⟨n,e,_⟩ := exists_divisor_eq a v
  rw [e,NNReal.coe_natCast]
  apply le_antisymm
  · apply ciSup_le
    intro k
    exact ((L).truncatedIndex_mono _ _ (show k ≤ k+n+1 by omega)).trans_eq
      (scalar_length A v ha e U (by omega))
  exact (scalar_length A v ha e U (Nat.le_succ n)).symm.le.trans
    (le_ciSup (finite_on A v c(a) h) _)

theorem scalar_cost (d : ℕ+) (h : IsDefinableFrom A.steps U) :
    cost A c((d:𝓞 F)) U = Real.log d * dim U := by
  have ne : (d:𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
  let s := (divisor (d:𝓞 F)).support
  have e : ∑ w ∈ s, w.normalizedLogNorm * (divisor (d:𝓞 F) w:ℝ) = Real.log d := by
    simpa using (normalizedLogAbsNorm_eq_sum_of_subset (u := (d : 𝓞 F))
      (s := s) Finset.Subset.rfl).symm
  unfold cost
  simp only [scalar_local A _ ne h,← mul_assoc]
  rw [tsum_eq_sum (s := s),← Finset.sum_mul,e]
  intro w hw
  simp [Finsupp.notMem_support_iff.mp hw]

end HeightGeometry.Tower
