import GainLimit

/-!
# One nonnegative number per opposite sweep

The supremum of the diagonal gains is the supremum
of the losses. Its definition uses finite sweeps only.
An infinite supremum is allowed here. The tests that
recover the local ranks attain a finite maximum.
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
local notation "D(" k ")" => (sweepDeficit A p k g z)
local notation "E(" b "," c ")" => (sweepGain A p g z b c)

open scoped ENNReal
def totalGain : ℝ≥0∞ := ⨆ d : ℕ+, ENNReal.ofReal E(d,d)

include onto

theorem totalGain_eq : totalGain A p g z = ⨆ d : ℕ+, ENNReal.ofReal D(d) := by
  unfold totalGain
  apply le_antisymm
  · exact iSup_mono fun k => ENNReal.ofReal_le_ofReal (gain_bounds A p g z onto k k).2
  refine iSup_le fun k => ?_
  have h := (ENNReal.continuous_ofReal.tendsto _).comp
    (gain_limit A p g z onto k denominator (fun w => grow_at w))
  apply le_of_tendsto h
  refine Eventually.of_forall fun j => le_iSup_of_le (k * denominator j) ?_
  exact ENNReal.ofReal_le_ofReal (gain_diagonal A p g z onto k (denominator j))

theorem gain_attained {a : ℝ} (h : ∀ k : ℕ+, D(d*k) = a) :
    0 ≤ a ∧ E(d,d) = a ∧ totalGain A p g z = ENNReal.ofReal a := by
  have eq : D(d) = a := by simpa only [mul_one] using h 1
  refine ⟨eq ▸ deficit_positive A p d g z onto,?_,?_⟩
  · rw [gain_eq,h,eq,add_sub_cancel_right]
  rw [totalGain_eq A p g z onto]
  refine le_antisymm (iSup_le fun k => ENNReal.ofReal_le_ofReal ?_)
    (le_iSup_of_le d (le_of_eq (congrArg ENNReal.ofReal eq.symm)))
  rw [← h k,mul_comm d k]
  exact deficit_grows A p g z onto k d

end HeightGeometry.Tower
