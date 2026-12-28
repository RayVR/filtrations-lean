import CapProducts
import SweepSlope

/-!
# The loss of the opposite sweep

Both the loss and the gain in area have a sign.
Increments of the loss decrease on multiples. The
proof uses the cap at each fixed cut. It does not
require an integrable bound for the uncapped loss.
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

def sweepDeficit := Real.log d * fieldSweep A p g z - arithmeticSweep A p d g z

local notation "D(" k ")" => (sweepDeficit A p k g z)

theorem deficit_eq (b c : ℕ+) :
    arithmeticSweep A p (b*c) g z - arithmeticSweep A p b g z - arithmeticSweep A p c g z =
      D(b) + D(c) - D(b*c) := by
  unfold sweepDeficit
  rw [log_mul]
  ring

include onto

theorem deficit_integral :
    Integrable (fun t => defect(d,t)) ∧ D(d) = ∫ t, defect(d,t) := by
  have l := (field_integral A p g z onto).1.const_mul (Real.log d)
  have r := cut_integrable A p p d in₀(A,frames g z) in₀(A,frames g (-z))
  refine ⟨l.sub r,?_⟩
  rw [integral_sub l r,integral_const_mul]
  rfl

theorem deficit_positive : 0 ≤ D(d) := by
  rw [(deficit_integral A p d g z onto).2]
  exact integral_nonneg fun t => (cut_between A p d g z onto t).1

theorem deficit_grows : D(b) ≤ D(b*c) := by
  obtain ⟨i,e⟩ := deficit_integral A p b g z onto
  obtain ⟨j,f⟩ := deficit_integral A p (b*c) g z onto
  rw [e,f]
  refine integral_mono i j fun t => ?_
  dsimp only
  rw [cut_loss A p _ g z onto,cut_loss A p _ g z onto]
  exact add_le_add (cap_grows A p X(t) b c (marked_input A _ _))
    (cap_grows A p Y(t) b c (marked_input A _ _))

theorem deficit_subadd : D(b*c) ≤ D(b) + D(c) := by
  obtain ⟨i,e⟩ := deficit_integral A p b g z onto
  obtain ⟨j,f⟩ := deficit_integral A p c g z onto
  obtain ⟨k,t⟩ := deficit_integral A p (b*c) g z onto
  rw [e,f,t,← integral_add i j]
  refine integral_mono k (i.add j) fun u => ?_
  dsimp only
  simp only [cut_loss A p _ g z onto]
  linarith only [cap_subadd A p X(u) b c (marked_input A _ _),
    cap_subadd A p Y(u) b c (marked_input A _ _)]

theorem deficit_increments : D(b*(d*c)) - D(d*c) ≤ D(b*d) - D(d) := by
  obtain ⟨i,e⟩ := deficit_integral A p (b*(d*c)) g z onto
  obtain ⟨j,f⟩ := deficit_integral A p (d*c) g z onto
  obtain ⟨k,t⟩ := deficit_integral A p (b*d) g z onto
  obtain ⟨l,u⟩ := deficit_integral A p d g z onto
  rw [e,f,t,u,← integral_sub i j,← integral_sub k l]
  refine integral_mono (i.sub j) (k.sub l) fun x => ?_
  dsimp only
  simp only [cut_loss A p _ g z onto]
  linarith only [cap_increments A p d X(x) b c (marked_input A _ _),
    cap_increments A p d Y(x) b c (marked_input A _ _)]

end HeightGeometry.Tower
