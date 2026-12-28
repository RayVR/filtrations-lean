import CutLoss

/-!
# Index differences on products of denominators

An extra factor increases the capped index less as
the initial depth grows. This statement holds before
and after the sum over places.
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

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (p : Matrix I J (𝓞 F)) (q : Matrix I H (𝓞 F)) (d : ℕ+)
  (U : A.M.Sub J) (V : A.M.Sub H)
open AdelicModel Tensor MeasureTheory
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
open Discrete Discrete.PartitionProfile Gaussian
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
variable (x : RealFiltration (A.M.Sub J)) (y : RealFiltration (A.M.Sub H))
  (g : J → LocalPerm) (z : J → Vec)
local notation "in₀(" A "," w ")" => (Windows.input (AdelicModel.toGaussianModel A) w)
variable (s : J → Label) {t : ℝ}
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (in₀(A,s)) t)
local notation "full" => (Real.log d * Fintype.card I)
variable {n : ℕ} [NeZero n]
local notation "X(" t ")" => hit(A,frames g z,t)
local notation "Y(" t ")" => hit(A,frames g (-z),(-t))
variable (onto : Function.Surjective p.mulVec) (τ : ℝ)
local notation "gen(" t ")" => (dim (Sub.map K(p) X(t) ⊓ Sub.map K(p) Y(t)))
local notation "score(" d "," t ")" => (cutValue A p p d X(t) Y(t))
variable (b c : ℕ+)
local notation "defect(" d "," t ")" => (Real.log d * gen(t) - score(d,t))

theorem order_mul : orderAt (b*c) v = orderAt b v + orderAt c v := by
  have nz : (b:𝓞 F) * c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr b.pos.ne') (Nat.cast_ne_zero.mpr c.pos.ne')
  have e : ((b*c:ℕ+) : 𝓞 F) = (b:𝓞 F) * c := by simp
  have k : (orderAt (b*c) v : ℝ≥0) = (orderAt b v : ℝ≥0) + orderAt c v := by
    rw [← order_eq,← order_eq,← order_eq,e,divisor_mul nz,Finsupp.add_apply]
  exact_mod_cast k

theorem log_mul : Real.log (b*c:ℕ+) = Real.log b + Real.log c := by
  rw [PNat.mul_coe,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr b.pos.ne')
    (Nat.cast_ne_zero.mpr c.pos.ne')]

variable (defU : IsDefinableFrom A.steps U)
include defU

theorem cap_increments :
    cappedCost A p (b*(d*c)) U - cappedCost A p (d*c) U ≤
      cappedCost A p (b*d) U - cappedCost A p d U := by
  classical
  unfold cappedCost
  rw [← (cap_sum A p _ U defU).tsum_sub (cap_sum A p _ U defU),
    ← (cap_sum A p _ U defU).tsum_sub (cap_sum A p _ U defU)]
  refine ((cap_sum A p _ U defU).sub (cap_sum A p _ U defU)).tsum_le_tsum
    (fun w => ?_) ((cap_sum A p _ U defU).sub (cap_sum A p _ U defU))
  simp only [← mul_sub,order_mul]
  exact mul_le_mul_of_nonneg_left (index_increments _ _ _ _ (Nat.le_add_right _ _))
    w.normalizedLogNorm_pos.le

theorem cap_subadd :
    cappedCost A p (b*c) U ≤ cappedCost A p b U + cappedCost A p c U := by
  classical
  unfold cappedCost
  rw [← (cap_sum A p b U defU).tsum_add (cap_sum A p c U defU)]
  refine (cap_sum A p _ U defU).tsum_le_tsum (fun w => ?_)
    ((cap_sum A p b U defU).add (cap_sum A p c U defU))
  rw [order_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (index_subadd _ _ _ _ _) w.normalizedLogNorm_pos.le

theorem cap_grows :
    cappedCost A p b U ≤ cappedCost A p (b*c) U := by
  classical
  refine (cap_sum A p _ U defU).tsum_le_tsum (fun w => ?_) (cap_sum A p _ U defU)
  rw [order_mul]
  exact mul_le_mul_of_nonneg_left ((A.lattices w).truncatedIndex_mono _ _ (Nat.le_add_right _ _))
    w.normalizedLogNorm_pos.le

end HeightGeometry.Tower
