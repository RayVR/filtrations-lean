import CapHeight

/-!
# The distance between two systems from graph differences

Stack the output below the equations. Subtract the slopes
for the two matrices to obtain the output rank.
A third system computes the intersection of two outputs.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] {A B : FiltrationCone F}
  {f : A.M.Hom B.M} {R : ℕ} {ξ : A} {w : ℕ → A.M.Filtration}
local notation "U" => hyperfilter ℕ
variable {ρ C c c' : ℝ} {Λ : ℝ≥0}
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
open Multiplicity (represents_indicators)
open HeightGeometry.Rate
local notation "pt(" S ")" => (ofFamily U (fun k => RealFiltration.indicator (S k)))
local notation "mul₀(" j ")" => ((Nat.factorial j):ℝ)
local notation "fact" => (fun k : ℕ => (Nat.factorial k:ℝ≥0))
variable {q p : ℕ → ℝ≥0} {a : ℝ} {S : ℕ → A.M.Sub Unit}
local notation "Form" => (PPFormula (𝓞 F) Mark Unit)
local notation "run(" w "," X ")" =>
  (PPFormula.eval w (algebraMap (𝓞 F) F) (mark (FiltrationCone.toAdelicModel X)))

variable (A)

def formulaRank (w : Form) : ℝ := by
  classical
  let D := markedBox A.toAdelicModel w.label
  exact limUnder atTop fun j =>
    graphDrop A.toAdelicModel w.rows (denominator j) D / Real.log (denominator j) -
    graphDrop A.toAdelicModel w.eqn (denominator j) D / Real.log (denominator j)

theorem formula_rank (w : Form) :
    formulaRank A w = dim run(w,A) := by
  classical
  have d := marked_definable A.toAdelicModel w.label
  have s := ((graph_slope A.toAdelicModel w.rows d).sub
    (graph_slope A.toAdelicModel w.eqn d)).limUnder_eq
  unfold formulaRank
  rw [s,PPFormula.eval,dim_map_infKer,← Matrix.fromRows_map]
  rfl

def formulaDistance (w z : Form) : ℝ :=
  formulaRank A w + formulaRank A z - 2 * formulaRank A (w.infComap 1 z)

theorem formula_distance (w z : Form) :
    formulaDistance A w z = dist run(w,A) run(z,A) := by
  rw [formulaDistance,formula_rank,formula_rank,formula_rank,PPFormula.eval_infComap,
    MetricLattice.dist_eq_val_add_sub]
  have e : (1 : Matrix Unit Unit (𝓞 F)).map (algebraMap (𝓞 F) F) = 1 := by
    ext i j
    simp
  rw [e,Sub.infComap_one]

theorem formula_definable (w : Form) :
    IsDefinableFrom A.steps run(w,A) :=
  ((marked_definable A.toAdelicModel w.label).infKer _).map _

theorem formula_value (w : Form) :
    unitValue A.toAdelicModel w.label w.eqn w.out = A.boxDeg 0 run(w,A) := rfl

end HeightGeometry.Tower
