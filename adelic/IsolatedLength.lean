import CutOpposites
import AreaDerivative

/-!
# Extract the deficiency at one prime power

Let a and b generate the power of the prime ideal.
Adjoin the two scalar matrices with unrestricted inputs.
Once the denominator contains that ideal power, the
deficiency of this enlarged row no longer changes.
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

theorem modular_expansion : Real.log d * dim (U.map K(p)) - modularRank A p d U =
    cappedCost A p d U := by
  classical
  have e : ∑ w ∈ (divisor δ).support,
      w.normalizedLogNorm * (divisor δ w:ℝ) = Real.log d := by
    simpa using (normalizedLogAbsNorm_eq_sum_of_subset (u := δ)
      (s := (divisor δ).support) Finset.Subset.rfl).symm
  unfold modularRank cappedCost
  rw [← e,Finset.sum_mul,← Finset.sum_sub_distrib,tsum_eq_sum (s := (divisor δ).support)]
  · apply Finset.sum_congr rfl
    intro w _
    rw [length_formula]
    ring
  intro w hw
  have z : orderAt d w = 0 := by
    rw [orderAt,Finsupp.notMem_support_iff.mp hw,Nat.floor_zero]
  rw [z,zero_length,mul_zero]

variable [DecidableEq I] {a b : 𝓞 F} {n : ℕ} [NeZero n]
  (ha : a ≠ 0) (u : divisor a v = n) (hb : b ∈ v.asIdeal^n)
  (away : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v →
    (a ≠ 0 ∧ divisor a w = 0) ∨ (b ≠ 0 ∧ divisor b w = 0))

include ha u hb away in
theorem isolated_length (depth : n ≤ orderAt d v) :
    Real.log d * Fintype.card I -
      modularRank A (withScalars p a b) d (withSpaces A I U) =
      v.normalizedLogNorm * (n * (Fintype.card I - dim (((r(n)).app U).map p))) := by
  have t := modular_expansion A (withScalars p a b) d (withSpaces A I U)
  rw [augmented_onto A p U ha,dim_top] at t
  rw [t,cappedCost,tsum_eq_single v]
  · let : NeZero (orderAt d v) := ⟨(NeZero.pos n).trans_le depth |>.ne'⟩
    rw [at_place A v p U ha u hb depth,length_image]
    ring
  intro w hw
  by_cases z : orderAt d w = 0
  · rw [z,zero_length,mul_zero]
  let : NeZero (orderAt d w) := ⟨z⟩
  rw [away_from_place A w p U ha (away w hw),mul_zero]

end HeightGeometry.Tower
