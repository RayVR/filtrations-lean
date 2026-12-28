import GraphLength

/-!
# The global degree drop and its finite local terms

The drop for the graph of p/d is the sum of the local
image lengths. Equivalently, subtract the sum of the
truncated indices from the generic rank times log d.
Only primes of d contribute.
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

variable [DecidableEq J] (p : Matrix I J (𝓞 F)) (d : ℕ+)
local notation "b(" a ")" => (a • (1 : Matrix J J (𝓞 F)))
local notation "π₀" => (Matrix.fromCols (0 : Matrix J I (𝓞 F)) (1 : Matrix J J (𝓞 F)))
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
variable {n k : ℕ} (U : A.M.Sub J)

def orderAt (d : ℕ+) (v : HeightOneSpectrum (𝓞 F)) : ℕ := ⌊divisor (d:𝓞 F) v⌋₊

omit [DecidableEq J] in
theorem order_eq : divisor δ v = orderAt d v := by
  obtain ⟨e,h,_⟩ := exists_divisor_eq δ v
  rw [orderAt,h,Nat.floor_natCast]

theorem graph_index_local (h : IsDefinableFrom A.steps U) :
    (L).index (graphMatrix p d) U - (L).truncatedIndex p U (orderAt d v) =
      (divisor δ v:ℝ) * (dim U - dim (U.map K(p))) := by
  by_cases z : orderAt d v = 0
  · have e : divisor δ v = 0 := by rw [order_eq,z,Nat.cast_zero]
    rw [graph_unit A v p d U e,z,zero_length,e,NNReal.coe_zero,zero_mul,sub_zero]
  let : NeZero (orderAt d v) := ⟨z⟩
  have len (k : ℕ) := graph_length A v p d U (order_eq v d) k
  rw [order_eq,NNReal.coe_natCast,sub_eq_iff_eq_add]
  apply le_antisymm
  · apply ciSup_le
    intro m
    exact ((L).truncatedIndex_mono _ _ (Nat.le_add_left m (orderAt d v))).trans_eq
      (sub_eq_iff_eq_add.mp (len m))
  exact (sub_eq_iff_eq_add.mp (len 0)).symm.le.trans
    (le_ciSup (finite_on A v (graphMatrix p d) h) _)

def cappedCost :=
  ∑' w : HeightOneSpectrum (𝓞 F), w.normalizedLogNorm *
    (A.lattices w).truncatedIndex p U (orderAt d w)

omit [DecidableEq J] in
theorem cap_sum (h : IsDefinableFrom A.steps U) :
    Summable fun w : HeightOneSpectrum (𝓞 F) => w.normalizedLogNorm *
      (A.lattices w).truncatedIndex p U (orderAt d w) := by
  classical
  exact Summable.of_nonneg_of_le (fun w => mul_nonneg w.normalizedLogNorm_pos.le
    ((A.lattices w).truncatedIndex_nonneg ..))
    (fun w => mul_le_mul_of_nonneg_left (le_ciSup (finite_on A w p h) _)
      w.normalizedLogNorm_pos.le) (cost_spec A p h).1

theorem graph_expansion (h : IsDefinableFrom A.steps U)
    (bound : ∀ i, mass (p i) ≤ (d:ℝ)) :
    graphDrop A p d U = Real.log d * dim (U.map K(p)) - cappedCost A p d U := by
  classical
  let s := (divisor δ).support
  have e : ∑ w ∈ s, w.normalizedLogNorm * (divisor δ w:ℝ) = Real.log d := by
    simpa using (normalizedLogAbsNorm_eq_sum_of_subset (u := δ)
      (s := s) Finset.Subset.rfl).symm
  have loss : cost A (graphMatrix p d) U - cappedCost A p d U =
      Real.log d * (dim U - dim (U.map K(p))) := by
    unfold cost cappedCost
    rw [← (cost_spec A (graphMatrix p d) h).1.tsum_sub (cap_sum A p d U h)]
    simp only [← mul_sub,graph_index_local A _ p d U h,← mul_assoc]
    rw [tsum_eq_sum (s := s),← Finset.sum_mul,e]
    intro w hw
    simp [Finsupp.notMem_support_iff.mp hw]
  rw [graph_degree A p d h bound]
  linarith only [loss]

end HeightGeometry.Tower
