import ModularMetric

/-!
# Two reference blocks in the arithmetic cut

Add an identity block to each matrix. A reference time
specifies when that block is available. The first block
is available up to b and the other from a onwards.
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
variable [DecidableEq I] (x : RealFiltration (A.M.Sub J)) (y : RealFiltration (A.M.Sub H))
  {a b : ℝ}
local notation "full" => (Real.log d * Fintype.card I)
local notation "cap(" t "," b ")" =>
  (RealFiltration.step (RealFiltration.const («L» := A.M.Sub I) b) t)

omit [DecidableEq I] in
theorem cut_symm :
    cutValue A p q d U V = cutValue A q p d V U := by
  apply Finset.sum_congr rfl
  intro w _
  unfold commonLength
  split
  · rfl
  simp only [inf_comm]

theorem cut_full :
    cutValue A (p.fromCols 1) q d (U.directSum (⊤ : A.M.Sub I)) V =
      modularRank A q d V := by
  apply Finset.sum_congr rfl
  intro w _
  unfold commonLength imageLength
  split
  · rfl
  simp only [reduced_sum,Reduction.app_top,Sub.map_one,sup_top_eq,top_inf_eq]

theorem rank_reference (t b : ℝ) :
    modularRank A (p.fromCols 1) d (U.directSum cap(t,b)) =
      if t ≤ b then full else modularRank A p d U := by
  rw [RealFiltration.step_const]
  split
  · rw [← total_weight (F := F) d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold imageLength
    split
    · rename_i h
      simp [h]
    simp only [reduced_sum,Reduction.app_top,Sub.map_one,sup_top_eq,dim_top,mul_assoc]
  apply Finset.sum_congr rfl
  intro w _
  unfold imageLength
  split
  · rfl
  simp only [reduced_sum,Reduction.app_bot,Sub.map_one,sup_bot_eq]

def referenceCut (a b t : ℝ) : ℝ :=
  cutValue A (p.fromCols 1) (q.fromCols 1) d
    ((x.step t).directSum cap(t,b)) ((y.step (-t)).directSum cap((-t),(-a)))

theorem reference_cases (le : a ≤ b) (t : ℝ) :
    referenceCut A p q d x y a b t =
      if t < a then modularRank A q d (y.step (-t))
      else if t ≤ b then full else modularRank A p d (x.step t) := by
  unfold referenceCut
  by_cases h : t ≤ b
  · rw [RealFiltration.step_const,ite_eq_left h,cut_full,rank_reference,ite_eq_left h]
    split_ifs <;> first | rfl | linarith
  have lt := le.trans (le_of_not_ge h)
  rw [cut_symm,RealFiltration.step_const,ite_eq_left (neg_le_neg lt),
    cut_full,rank_reference,ite_eq_right h,ite_eq_right (not_lt.mpr lt)]

end HeightGeometry.Tower
