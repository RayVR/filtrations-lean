import ArithmeticArea

/-!
# Bounds for all arithmetic cuts

The intersection length is bounded by either image length.
At each prime power it is computed in the quotient with
its normalized dimension.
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

theorem modular_bounds :
    0 ≤ modularRank A p d U ∧ modularRank A p d U ≤ Real.log d * dim (U.map K(p)) := by
  constructor
  · apply Finset.sum_nonneg
    intro w _
    apply mul_nonneg w.normalizedLogNorm_pos.le
    unfold imageLength
    split
    · exact le_rfl
    exact mul_nonneg (Nat.cast_nonneg _) (dim_bot.symm.le.trans (dim_mono bot_le))
  rw [← total_weight (F := F) d,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  rw [length_formula,order_eq,NNReal.coe_natCast,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (sub_le_self _ ((A.lattices w).truncatedIndex_nonneg ..)) w.normalizedLogNorm_pos.le

theorem cut_bounds :
    0 ≤ cutValue A p q d U V ∧ cutValue A p q d U V ≤ modularRank A p d U := by
  constructor
  · apply Finset.sum_nonneg
    intro w _
    apply mul_nonneg w.normalizedLogNorm_pos.le
    unfold commonLength
    split
    · exact le_rfl
    exact mul_nonneg (Nat.cast_nonneg _) (dim_bot.symm.le.trans (dim_mono bot_le))
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ w.normalizedLogNorm_pos.le
  unfold commonLength imageLength
  split
  · exact le_rfl
  exact mul_le_mul_of_nonneg_left (dim_mono inf_le_left) (Nat.cast_nonneg _)

theorem cut_continuous :
    Continuous (fun X : A.M.Sub J × A.M.Sub H => cutValue A p q d X.1 X.2) := by
  unfold cutValue
  apply continuous_finsetSum
  intro w hw
  have e : orderAt d w ≠ 0 := by
    intro z
    exact (Finsupp.mem_support_iff.mp hw) (by rw [order_eq,z,Nat.cast_zero])
  let : NeZero (orderAt d w) := ⟨e⟩
  simp only [commonLength,dite_eq_right e,dim,Sub.map]
  fun_prop

end HeightGeometry.Tower
