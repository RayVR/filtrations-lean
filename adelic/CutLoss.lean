import GenericSweep

/-!
# The loss from reduction at each cut

The two defects add. There is no term for a defect of
their sum because the two images span in every quotient.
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

theorem capped_bound (h : IsDefinableFrom A.steps U) :
    0 ≤ cappedCost A p d U ∧ cappedCost A p d U ≤ cost A p U := by
  classical
  constructor
  · rw [← modular_expansion]
    exact sub_nonneg.mpr (modular_bounds A p d U).2
  exact (cap_sum A p d U h).tsum_le_tsum
    (fun w => mul_le_mul_of_nonneg_left (le_ciSup (finite_on A w p h) _)
      w.normalizedLogNorm_pos.le) (cost_spec A p h).1

theorem marked_input (t : ℝ) : IsDefinableFrom A.steps hit(A,s,t) := by
  rw [column_labels]
  exact marked_definable _ _

include onto

theorem combined_full :
    modularRank A (p.fromCols p) d ((X(τ)).directSum Y(τ)) = full := by
  rw [← total_weight (F := F) d,Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  have e : orderAt d w ≠ 0 := by
    intro u
    exact (Finsupp.mem_support_iff.mp hw) (by rw [order_eq,u,Nat.cast_zero])
  let : NeZero (orderAt d w) := ⟨e⟩
  simp only [imageLength,dite_eq_right e,reduced_sum,opposite_span A w p g z onto,
    dim_top,mul_assoc]

theorem cut_loss :
    Real.log d * gen(τ) - score(d,τ) =
      cappedCost A p d X(τ) + cappedCost A p d Y(τ) := by
  rw [cut_identity,combined_full A p d g z onto,field_rank A p g z onto,
    ← modular_expansion,← modular_expansion]
  ring

theorem cut_between :
    0 ≤ Real.log d * gen(τ) - score(d,τ) ∧
    Real.log d * gen(τ) - score(d,τ) ≤ cost A p X(τ) + cost A p Y(τ) := by
  rw [cut_loss A p d g z onto]
  have l := capped_bound A p d X(τ) (marked_input A _ _)
  have r := capped_bound A p d Y(τ) (marked_input A _ _)
  exact ⟨add_nonneg l.1 r.1,add_le_add l.2 r.2⟩

end HeightGeometry.Tower
