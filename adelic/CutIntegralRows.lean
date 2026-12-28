import CutBounds
import KernelValue
import AreaDifference
import GraphGeometry

/-!
# The integral of the common length

The two filtrations may be unrelated and the two matrices
need not be onto. The smaller of the two image lengths
gives an integrable bound in the two tails.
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

theorem cut_integrable :
    Integrable (fun t => cutValue A p q d (x.step t) (y.step (-t))) := by
  have m := (cut_continuous A p q d).comp_stronglyMeasurable
    (x.stronglyMeasurable_step.prodMk (y.stronglyMeasurable_step.comp_measurable
      (show Measurable (fun t : ℝ => -t) by fun_prop)))
  have h := (modular_tail A p d x 0).add (modular_tail A q d y 0).comp_neg
  apply h.mono' m.aestronglyMeasurable
  have nz : ∀ᵐ t : ℝ, t ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [nz] with t ht
  rw [Real.norm_of_nonneg (cut_bounds A p q d _ _).1,Pi.add_apply]
  rcases ht.lt_or_gt with lt|gt
  · rw [Set.indicator_of_notMem (not_lt.mpr lt.le : t ∉ Ioi (0:ℝ)),
      Set.indicator_of_mem (neg_pos.mpr lt : -t ∈ Ioi (0:ℝ)),zero_add,cut_symm]
    exact (cut_bounds A q p d _ _).2
  rw [Set.indicator_of_mem (gt : t ∈ Ioi (0:ℝ)),
    Set.indicator_of_notMem (not_lt.mpr (neg_nonpos.mpr gt.le) : -t ∉ Ioi (0:ℝ)),add_zero]
  exact (cut_bounds A p q d _ _).2

/-- Use opposite scores in the specified frame of each column. -/
def arithmeticSweep : ℝ :=
  ∫ t, cutValue A p p d ((in₀(A,frames g z)).step t) ((in₀(A,frames g (-z))).step (-t))

theorem column_labels (s : J → Label) (t : ℝ) :
    (in₀(A,s)).step t = markedBox A (fun j => ((s j).1,t-(s j).2)) := rfl

theorem column_reference (s : J → Label) (b t : ℝ) :
    (in₀(A,Windows.mark I s b)).step t =
      ((in₀(A,s)).step t).directSum ((const («L» := A.M.Sub I) b).step t) := by
  rw [column_labels,markedBox,Sub.box_sum,column_labels]
  refine congrArg (Sub.directSum (markedBox A _)) ?_
  have e : mark A (0,t-b) = if t ≤ b then ⊤ else ⊥ := by
    simp [mark,A.filtration_zero,RealFiltration.step_zero]
  change Sub.box (fun _ : I => mark A (0,t-b)) = _
  rw [step_const]
  simp only [e]
  split
  · exact Sub.top_pow
  exact Sub.bot_pow

end HeightGeometry.Tower
