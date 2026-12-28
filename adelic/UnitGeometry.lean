import UnitTable
import BoxBounds

/-!
# Reconstruction from the unit-box degrees

The test gives one real number per linear formula.
Agreement on the tests gives all box degrees, even
for real radii. The marked isometry also preserves the
local pairings.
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

variable {A B f}

theorem outside (l : J → ℝ) (h : ¬ IsDefinableFrom A.steps U) :
    A.boxDeg l U = 0 := by
  have none : IsEmpty {E : A.Presentation U // E.FitsIn l} := by
    constructor
    rintro ⟨E,_⟩
    exact h (E.map_eq ▸ E.A.mem.map K(E.p))
  rw [AdelicModel.boxDeg,Real.iSup_of_isEmpty]

theorem SameUnitValues.box (h : SameUnitValues A B)
    (hf : PreservesMarks A B f) (hp : SamePairings A B f)
    (hu : IsDefinableFrom A.steps U) (l : J → ℝ) :
    A.boxDeg l U = B.boxDeg l (f.app U) := by
  classical
  have dr : 0 ≤ dim U := dim_bot.symm.le.trans (dim_mono bot_le)
  have approx (ε : ℝ) (he : 0 < ε) :
      A.boxDeg l U ≤ B.boxDeg l (f.app U) + ε ∧ B.boxDeg l (f.app U) ≤ A.boxDeg l U + ε := by
    let δ := ε / (dim U+1)
    have pos : 0 < δ := by unfold δ; positivity
    obtain ⟨m,b,d,t,i,u,v⟩ := round_box l pos
    have k := PreservesMarks.definable hf hu
    have a := sandwich A hu l m b d t δ i u v
    have c := sandwich B k l m b d t δ i u v
    let M := Matrix.diagonal fun j : J => (m j:𝓞 F)
    have eq : A.boxDeg 0 (U.map K(M)) = B.boxDeg 0 ((f.app U).map K(M)) :=
      (SameUnitValues.unit h hf (hu.map _)).trans (congrArg (B.boxDeg 0) (f.app_map _ _))
    have g := SamePairings.index_cost hp M hu k
    dsimp only at a c
    rw [eq,g] at a
    rw [f.dim_app] at c
    have prod : δ * (dim U+1) = ε := div_mul_cancel₀ _ (by positivity)
    rw [mem_Icc] at a c
    constructor <;> linarith only [a.1,a.2,c.1,c.2,prod,pos]
  exact le_antisymm (le_of_forall_pos_le_add fun ε he => (approx ε he).1)
    (le_of_forall_pos_le_add fun ε he => (approx ε he).2)

theorem unit_iff_geometry :
    SameUnitValues A B ↔ ∃! f : A.M.Hom B.M,
      PreservesMarks A B f ∧ SamePairings A B f ∧ PreservesDegrees A B f := by
  refine ⟨fun h => ?_,fun ⟨_,⟨hf,_,hd⟩,_⟩ => PreservesDegrees.values hd hf⟩
  have e : EqualCosts A B := SameAsymptotes.costs (SameGraphDrops.asymptotes (SameUnitValues.graphs h))
  obtain ⟨g,j,⟨hg,hp⟩,⟨hj,_⟩,inv,_⟩ := EqualCosts.isomorphism e
  refine ⟨g,⟨hg,hp,?_⟩,fun _ r => marks_unique r.1 hg⟩
  intro J _ l X
  by_cases inside : IsDefinableFrom A.steps X
  · exact SameUnitValues.box h hg hp inside l
  have out : ¬ IsDefinableFrom B.steps (g.app X) := by
    intro u
    have r := PreservesMarks.definable hj u
    rw [inv] at r
    exact inside r
  rw [outside l inside,outside l out]

end HeightGeometry.Tower
