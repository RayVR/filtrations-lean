import GraphGeometry

/-!
# One unit-box degree for each system of linear equations

The labels specify a product of steps. The variables
satisfy homogeneous integral equations. The output
matrix selects an image of the solution space.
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
variable (B : AdelicModel F) {V : B.M.Sub J} (f : A.M.Hom B.M)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)

def unitValue (s : J → Mark) (q : Matrix H J (𝓞 F)) (p : Matrix I J (𝓞 F)) : ℝ :=
  A.boxDeg 0 (((markedBox A s).infKer K(q)).map K(p))

def SameUnitValues : Prop := ∀ {H I J : Type} [Fintype H] [Fintype I] [Fintype J]
    (s : J → Mark) (q : Matrix H J (𝓞 F)) (p : Matrix I J (𝓞 F)),
  unitValue A s q p = unitValue B s q p

def PreservesDegrees : Prop := ∀ {J : Type} [Fintype J] (l : J → ℝ) (X : A.M.Sub J),
  A.boxDeg l X = B.boxDeg l (f.app X)

theorem without_equations (s : J → Mark) (p : Matrix I J (𝓞 F)) :
    unitValue A s (0 : Matrix Unit J (𝓞 F)) p = A.boxDeg 0 ((markedBox A s).map K(p)) := by
  have z : (markedBox A s).infKer K((0 : Matrix Unit J (𝓞 F))) = markedBox A s := by
    apply Sub.ext
    intro x
    simp [Sub.mem_infKer]
  rw [unitValue,z]

variable {A B f}

theorem SameUnitValues.graphs (h : SameUnitValues A B) : SameGraphDrops A B := by
  intro I J _ _ _ p d s _
  have e (t : Matrix J J (𝓞 F)) := h s (0 : Matrix Unit J (𝓞 F)) t
  have r := e 1
  have g := h s (0 : Matrix Unit J (𝓞 F)) (graphMatrix p d)
  rw [without_equations,without_equations] at r g
  simp at r
  rw [graphDrop,graphDrop,g,r]

theorem PreservesMarks.images (hf : PreservesMarks A B f)
    (s : J → Mark) (q : Matrix H J (𝓞 F)) (p : Matrix I J (𝓞 F)) :
    f.app (((markedBox A s).infKer K(q)).map K(p)) =
      ((markedBox B s).infKer K(q)).map K(p) := by
  rw [f.app_map,f.app_infKer,PreservesMarks.box hf]

theorem as_image (h : IsDefinableFrom A.steps U) :
    ∃ w : PPFormula (𝓞 F) Mark J, ((markedBox A w.label).infKer K(w.eqn)).map K(w.out) = U :=
  PPFormula.exists_eval_eq (R := 𝓞 F) (N := A.M) (U := mark A)
    (by rw [A.steps_union_bot_top]; exact subset_rfl) h

theorem PreservesMarks.definable (hf : PreservesMarks A B f)
    (h : IsDefinableFrom A.steps U) : IsDefinableFrom B.steps (f.app U) := by
  obtain ⟨w,rfl⟩ := as_image h
  rw [PreservesMarks.images hf]
  exact ((marked_definable B _).infKer _).map _

theorem SameUnitValues.unit (h : SameUnitValues A B) (hf : PreservesMarks A B f)
    (hu : IsDefinableFrom A.steps U) : A.boxDeg 0 U = B.boxDeg 0 (f.app U) := by
  obtain ⟨w,rfl⟩ := as_image hu
  rw [PreservesMarks.images hf]
  exact h w.label w.eqn w.out

theorem PreservesDegrees.values (h : PreservesDegrees A B f) (hf : PreservesMarks A B f) :
    SameUnitValues A B := by
  intro H I J _ _ _ s q p
  rw [unitValue,unitValue,h,PreservesMarks.images hf]

end HeightGeometry.Tower
