import EqualImages

/-!
# Products of marked subspaces

A label consists of a partition profile and a real
threshold. One constant label gives a free variable.
The tests on products extend to all formulas made
from integral equations and linear images.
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

variable (B : AdelicModel F) {U : A.M.Sub J} {V : B.M.Sub J}
local notation "L'" => (LocalLattices.toIntegralStructure (B.lattices v))
local notation "u(" k ")" => (reduction L k)
local notation "u'(" k ")" => (reduction L' k)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)

def mark (t : Mark) := (A.filtration t.1).step t.2

def markedBox (s : J → Mark) : A.M.Sub J :=
  Sub.box fun j => mark A (s j)

theorem marked_definable (s : J → Mark) :
    IsDefinableFrom A.steps (markedBox A s) :=
  .box fun j => .of_mem ⟨s j,rfl⟩

theorem marked_sum (s : I → Mark) (t : J → Mark) :
    markedBox A (Sum.elim s t) = (markedBox A s).directSum (markedBox A t) :=
  Sub.box_sum _

theorem marked_free (I : Type) [Fintype I] :
    markedBox A (fun _ : I => (0,0)) = ⊤ := by
  have e : mark A (0,0) = ⊤ := by
    simp [mark,A.filtration_zero,RealFiltration.step_zero]
  unfold markedBox
  simp only [e]
  apply Sub.ext
  intro x
  simp

theorem free_kernel (U : A.M.Sub J) {H : Type} [Fintype H] (p : Matrix H J (𝓞 F)) :
    ((⊤ : A.M.Sub I).directSum U).infKer (((0 : Matrix H I (𝓞 F)).fromCols p).mapAlgebraMap F)
      = (⊤ : A.M.Sub I).directSum (U.infKer (p.mapAlgebraMap F)) := by
  apply Sub.ext
  intro x
  simp [Sub.mem_infKer, Sub.mem_directSum, Matrix.mapAlgebraMap,fromCols_map,onTuples_fromCols]

def ProductRanks : Prop :=
  ∀ {J : Type} [Fintype J] (s : J → Mark),
    SameImages A v B (markedBox A s) (markedBox B s)

variable {A B v}

theorem ProductRanks.formula (h : ProductRanks A v B) (w : PPFormula (𝓞 F) Mark I) :
    SameImages A v B (w.eval (algebraMap (𝓞 F) F) (mark A))
      (w.eval (algebraMap (𝓞 F) F) (mark B)) := by
  have t : SameImages A v B ((⊤ : A.M.Sub I).directSum (markedBox A w.label))
      ((⊤ : B.M.Sub I).directSum (markedBox B w.label)) := by
    rw [← marked_free A I,← marked_free B I,← marked_sum,← marked_sum]
    exact h _
  have d := marked_definable A w.label
  have g := marked_definable B w.label
  intro H _ q n _
  refine SameImages.image (v := v) ?_ (d.infKer (w.eqn.mapAlgebraMap F))
    (g.infKer (w.eqn.mapAlgebraMap F)) w.out q n
  rw [← free_kernel,← free_kernel]
  exact SameImages.kernel t (.directSum .top d) (.directSum .top g) _

theorem SameImages.dimension (h : SameImages A v B U V) : dim U = dim V := by
  classical
  have e := h (1 : Matrix J J (𝓞 F)) 1
  rw [Sub.map_one,Sub.map_one,Reduction.dim_app,Reduction.dim_app] at e
  exact e

theorem ProductRanks.generic (h : ProductRanks A v B) (s : J → Mark) (p : Matrix I J F) :
    dim ((markedBox B s).map p) = dim ((markedBox A s).map p) := by
  obtain ⟨a,t,e,r⟩ := Matrix.exists_mapAlgebraMap_eq_smul (O := 𝓞 F) p
  have k := SameImages.dimension (SameImages.kernel (h s) (marked_definable A s)
    (marked_definable B s) t)
  have d := SameImages.dimension (h s)
  have x := dim_map_add_dim_infKer (t.mapAlgebraMap F) (markedBox B s)
  have y := dim_map_add_dim_infKer (t.mapAlgebraMap F) (markedBox A s)
  rw [r,Sub.map_smul_of_isUnit e] at x y
  rw [r] at k
  linarith only [k,d,x,y]

end HeightGeometry.Tower
