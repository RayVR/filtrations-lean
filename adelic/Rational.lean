import Marked
import Lib.Valuation.AbsoluteValue.Hyperrat
import Lib.Field.Transcendence.Derivation

/-!
# The rational field and the derivations seen by a height scale

The degree of a marked line in a square of the adelic module
recovers rational height exactly. A bound on its growth picks out
the field of sequences at that scale. Sublinear growth picks out
precisely the elements killed by all relative derivations.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

open Asymptotics Hyperrat

/-- The graph of the rational scalar x has coordinates (x,1). -/
def graphHeight (x : ℚ) : ℝ :=
  A.boxDeg 0 (⊤ : A.M.Sub Unit) - A.boxDeg 0 (graph A (x : K))

/-- The exact identity holds in every adelic model over every number field. -/
theorem graph_eq (x : ℚ) : graphHeight A x = absLogHeight₁ x := by
  obtain ⟨g,left⟩ := primitive (K := K) x
  have eq (c : ℝ) : graphHeight A x ≤ c ↔ absLogHeight₁ x ≤ c := by
    rw [graphHeight,← graph_rat]
    change loss A (column K (coordinates x)) ≤ c ↔ _
    rw [integer_bound A left,Rat.absLogHeight₁_le_iff]
    simp [Fin.forall_fin_two, coordinates]
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

variable {I : Type} {U : Ultrafilter I} {L : U.Scale} {x : I → ℚ} {u : Hyperrat L}

/-- The field of rational germs of bounded height growth is intrinsic to
the degrees of marked lines, given the field operations on the labels. -/
theorem field_iff (x : I → ℚ) (L : U.Scale) :
    (↑x : Filter.Germ (↑U : Filter I) ℚ) ∈ Hyperrat L ↔
      (fun i => graphHeight A (x i)) =O[U] L.1 := by
  simp only [graph_eq]
  constructor
  · intro h
    exact isBigO_of_coe_eq (a := ⟨_,h⟩) rfl
  intro h
  exact ⟨x,h,rfl⟩

/-- The field of constants consists of the sublinear graphs. -/
theorem constants_iff (rep : ↑x = u.1) :
    u ∈ smallHeightField L ↔ (fun i => graphHeight A (x i)) =o[U] L.1 := by
  simp only [graph_eq,mem_smallHeightField_iff_isLittleO rep]

/-- A graph is sublinear exactly when every relative derivation kills
its slope. These are derivations of the field of germs. -/
theorem differentials_iff (rep : ↑x = u.1) :
    (fun i => graphHeight A (x i)) =o[U] L.1 ↔
      ∀ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D u = 0 := by
  rw [← constants_iff A rep]
  constructor
  · intro h D
    exact D.map_algebraMap ⟨u,h⟩
  intro h
  exact mem_smallHeightField_of_isAlgebraic (Derivation.isAlgebraic_of_forall_apply_eq_zero h)

/-- If the slope has nonzero differential, a relative derivation
can take it to any specified value. -/
theorem prescribe (rep : ↑x = u.1)
    (growth : ¬ (fun i => graphHeight A (x i)) =o[U] L.1) (w : Hyperrat L) :
    ∃ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D u = w := by
  have tr : Transcendental (smallHeightField L) u :=
    fun alg => growth ((constants_iff A rep).mp (mem_smallHeightField_of_isAlgebraic alg))
  obtain ⟨D,hD⟩ := Derivation.exists_apply_eq_of_algebraicIndependent (t := fun _ : Unit => u)
    (algebraicIndependent_unique_type_iff.mpr tr) (fun _ => w)
  exact ⟨D,hD ()⟩

end ArithmeticLine
