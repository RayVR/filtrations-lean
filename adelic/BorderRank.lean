import BorderLength

/-!
# The change in modular rank

The identity block contributes log d times its input dimension.
The formula applies to every subspace, at arbitrary places and
with no restriction on how the subspace arose.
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
variable [DecidableEq I] (T : A.M.Sub I) (c : ℕ+)
local notation "bdr(" p ")" => (Matrix.fromCols p (1 : Matrix I I (𝓞 F)))
local notation "X₀" => (Sub.directSum U T)
local notation "mulI" => (δ • (1 : Matrix I I (𝓞 F)))

theorem support_mul :
    (divisor (c:𝓞 F)).support ⊆ (divisor ((c*d:ℕ+):𝓞 F)).support := by
  intro w hw
  have pos : orderAt c w ≠ 0 := by
    intro e
    exact (Finsupp.mem_support_iff.mp hw) (by rw [order_eq,e,Nat.cast_zero])
  rw [Finsupp.mem_support_iff,order_eq,order_mul]
  exact Nat.cast_ne_zero.mpr (by omega)

omit [DecidableEq I] in
theorem rank_sum {s : Finset (HeightOneSpectrum (𝓞 F))} (h : (divisor δ).support ⊆ s) :
    modularRank A p d U = ∑ w ∈ s, w.normalizedLogNorm * imageLength A w p d U := by
  apply Finset.sum_subset h
  intro w _ out
  have z : orderAt d w = 0 := by
    rw [orderAt,Finsupp.notMem_support_iff.mp out,Nat.floor_zero]
  rw [imageLength,dite_eq_left z,mul_zero]

theorem border_rank :
    modularRank A bdr(δ • p) (c*d) X₀ =
      modularRank A bdr(p) c X₀ + Real.log d * dim T := by
  classical
  have h : (divisor δ).support ⊆ (divisor ((c*d:ℕ+):𝓞 F)).support := by
    rw [mul_comm c d]
    exact support_mul _ _
  rw [rank_sum A _ c _ (support_mul d c),← modular_id A d T,rank_sum A _ d _ h,modularRank,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [border_length,← mul_add]
  unfold imageLength
  by_cases u : orderAt d w = 0
  · simp [u]
  simp only [dite_eq_right u,Sub.map_one,Reduction.dim_app]

end HeightGeometry.Tower
