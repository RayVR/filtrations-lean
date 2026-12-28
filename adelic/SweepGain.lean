import SweepDeficit

/-!
# Excess over the sum of two sweeps

The gain cancels the full term proportional to log d.
It increases in both arguments under divisibility.
The diagonal therefore has the same upper bounds as
the two-variable function.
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

def sweepGain := arithmeticSweep A p (b*c) g z - arithmeticSweep A p b g z -
  arithmeticSweep A p c g z

local notation "E(" b "," c ")" => (sweepGain A p g z b c)

theorem gain_comm : E(b,c) = E(c,b) := by
  unfold sweepGain
  rw [mul_comm b c,sub_right_comm]

theorem gain_eq : E(b,c) = D(b) + D(c) - D(b*c) :=
  deficit_eq A p g z b c

include onto

theorem gain_bounds : 0 ≤ E(b,c) ∧ E(b,c) ≤ D(b) := by
  rw [gain_eq]
  refine ⟨sub_nonneg.mpr (deficit_subadd A p g z onto b c),?_⟩
  rw [mul_comm b c]
  linarith only [deficit_grows A p g z onto c b]

theorem gain_grows : E(b,d) ≤ E(b,d*c) := by
  rw [gain_eq,gain_eq]
  linarith only [deficit_increments A p d g z onto b c]

theorem diagonal_grows : E(b,b) ≤ E(b*c,b*c) :=
  (gain_grows A p b g z onto b c).trans
    ((gain_comm A p g z b (b*c)).le.trans (gain_grows A p b g z onto (b*c) c))

theorem gain_diagonal : E(b,c) ≤ E(b*c,b*c) := by
  apply le_trans (b := E(b,b*c))
  · rw [mul_comm b c]
    exact gain_grows A p c g z onto b b
  rw [gain_comm]
  exact gain_grows A p b g z onto (b*c) c

end HeightGeometry.Tower
