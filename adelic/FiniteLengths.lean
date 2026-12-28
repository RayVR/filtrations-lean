import GraphExpansion

/-!
# A sum of image lengths for the degree of a graph

The summands depend only on the reductions at the
prime powers in the denominator.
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

def imageLength : ℝ :=
  if e : orderAt d v = 0 then 0 else
    let : NeZero (orderAt d v) := ⟨e⟩
    orderAt d v * dim (((r(orderAt d v)).app U).map p)

omit [DecidableEq J] in
theorem length_formula :
    imageLength A v p d U =
      (divisor δ v:ℝ) * dim (U.map K(p)) - (L).truncatedIndex p U (orderAt d v) := by
  rw [order_eq,NNReal.coe_natCast,imageLength]
  split
  · rename_i h
    rw [h,zero_length,Nat.cast_zero,zero_mul,sub_zero]
  rename_i e
  let : NeZero (orderAt d v) := ⟨e⟩
  rw [length_image]
  ring

theorem graph_finite (h : IsDefinableFrom A.steps U)
    (bound : ∀ i, mass (p i) ≤ (d:ℝ)) :
    graphDrop A p d U = ∑ w ∈ (divisor δ).support,
      w.normalizedLogNorm * imageLength A w p d U := by
  let s := (divisor δ).support
  have e : ∑ w ∈ s, w.normalizedLogNorm * (divisor δ w:ℝ) = Real.log d := by
    simpa using (normalizedLogAbsNorm_eq_sum_of_subset (u := δ)
      (s := s) Finset.Subset.rfl).symm
  rw [graph_expansion A p d U h bound,← e,cappedCost,tsum_eq_sum (s := s),
    Finset.sum_mul,← Finset.sum_sub_distrib]
  · apply Finset.sum_congr rfl
    intro w _
    rw [length_formula]
    ring
  intro w hw
  have z : orderAt d w = 0 := by
    rw [orderAt,Finsupp.notMem_support_iff.mp hw,Nat.floor_zero]
  rw [z,zero_length,mul_zero]

end HeightGeometry.Tower
