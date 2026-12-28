import GenericModel
import FiniteContact

/-!
# The geometry determined by global indices on the marked products

The observation is a real number for each integral
matrix with a label on each column. Neither the prime
nor a depth is an argument. Equality of the observations
determines a unique marked isometry. It preserves all
the local pairings on all powers.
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

/-- The total logarithmic indices agree on products of steps. -/
def EqualCosts : Prop := ∀ {I J : Type} [Fintype I] [Fintype J]
    (p : Matrix I J (𝓞 F)) (s : J → Mark),
  cost A p (markedBox A s) = cost B p (markedBox B s)

variable {A B}

theorem EqualCosts.ranks (h : EqualCosts A B) : ProductRanks A v B := by
  classical
  intro J _ s I _ p n _
  apply cost_reads_image A v B
  intro a b
  let t := Sum.elim (Sum.elim s (fun _ : I => ((0,0) : Mark))) (fun _ : I => ((0,0) : Mark))
  have e := congrArg ENNReal.ofReal (h (withScalars p a b) t)
  rw [← (cost_spec A _ (marked_definable A t)).2.2,
    ← (cost_spec B _ (marked_definable B t)).2.2] at e
  simp only [t,marked_sum,marked_free] at e
  exact e

variable {v} {f : A.M.Hom B.M}

theorem ProductRanks.all (h : ProductRanks A v B) (hf : PreservesMarks A B f)
    (X : A.M.Sub J) : SameImages A v B X (f.app X) := by
  intro I _ p n _
  have d : DenseRange (fun w : PPFormula (𝓞 F) Mark J =>
      w.eval (algebraMap (𝓞 F) F) (mark A)) := by
    refine (A.dense J).mono ?_
    intro U hU
    exact PPFormula.exists_eval_eq (R := 𝓞 F) (N := A.M) (U := mark A)
      (by rw [A.steps_union_bot_top]; exact subset_rfl) hU
  have c {M : RankModule (𝓞 F)} : Continuous (fun X : M.Sub J => X.map p) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by
      intro Y Z
      simpa using RankModule.dist_map_le p Y Z)).continuous
  refine d.induction_on X (isClosed_eq (by fun_prop (disch := exact c))
    (by fun_prop (disch := exact c))) ?_
  intro w
  rw [f.app_eval,show (fun x => f.app (mark A x)) = mark B from funext hf]
  exact ProductRanks.formula h w p n

theorem ProductRanks.indices (h : ProductRanks A v B) (hf : PreservesMarks A B f)
    (n : ℕ) [NeZero n] : Indices A v B f n := by
  intro I J _ _ p U
  rw [length_image,length_image,ProductRanks.all h hf U p n,← f.app_map,f.dim_app]

theorem EqualCosts.pairings (h : EqualCosts A B) (hf : PreservesMarks A B f) :
    SamePairings A B f := by
  intro w I _ y x
  exact cofinal_pairing (v := w) y x (Eventually.frequently (Eventually.of_forall
    fun k => ProductRanks.indices (EqualCosts.ranks w h) hf k))

theorem SamePairings.costs (h : SamePairings A B f) (hf : PreservesMarks A B f) :
    EqualCosts A B := by
  classical
  intro I J _ _ p s
  have e : f.app (markedBox A s) = markedBox B s :=
    (f.isLax.map_box _).trans (congrArg Sub.box (funext fun i => hf (s i)))
  have g := SameTotals.graph (SamePairings.totals h) p (markedBox A s)
  have c := (cost_spec A p (marked_definable A s)).2
  have d := (cost_spec B p (marked_definable B s)).2
  rw [e,c.2,d.2] at g
  exact (ENNReal.ofReal_eq_ofReal_iff c.1 d.1).mp g

theorem costs_iff_geometry :
    EqualCosts A B ↔ ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f := by
  refine ⟨fun h => ?_,fun ⟨_,⟨hf,h⟩,_⟩ => SamePairings.costs h hf⟩
  obtain ⟨w⟩ := (inferInstance : Nonempty (HeightOneSpectrum (𝓞 F)))
  obtain ⟨g,hg,unique⟩ := ProductRanks.extension (EqualCosts.ranks w h)
  exact ⟨g,⟨hg,EqualCosts.pairings h hg⟩,fun k hk => unique k hk.1⟩

theorem EqualCosts.isomorphism (h : EqualCosts A B) :
    ∃ (g : A.M.Hom B.M) (j : B.M.Hom A.M),
      (PreservesMarks A B g ∧ SamePairings A B g) ∧
      (PreservesMarks B A j ∧ SamePairings B A j) ∧
      (∀ {I : Type} [Fintype I] (X : A.M.Sub I), j.app (g.app X) = X) ∧
      (∀ {I : Type} [Fintype I] (X : B.M.Sub I), g.app (j.app X) = X) := by
  obtain ⟨g,hg,_⟩ := costs_iff_geometry.mp h
  have rev : EqualCosts B A := fun p s => (h p s).symm
  obtain ⟨j,hj,_⟩ := costs_iff_geometry.mp rev
  exact ⟨g,j,hg,hj,marks_inverse hg.1 hj.1,marks_inverse hj.1 hg.1⟩

end HeightGeometry.Tower
