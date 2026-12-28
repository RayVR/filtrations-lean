import CostGeometry
import GraphAsymptote

/-!
# Reconstruction from degrees of graphs inside a unit box

Subtract the degree of the graph of p / d from that
of the marked product. It suffices that the difference
between two models tends to zero along factorials.
Conversely the reconstructed geometry gives exact
agreement for every matrix with row masses at most d.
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

def SameGraphDrops : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (p : Matrix I J (𝓞 F))
    (d : ℕ+) (s : J → Mark), (∀ i, mass (p i) ≤ (d:ℝ)) →
    graphDrop A p d (markedBox A s) = graphDrop B p d (markedBox B s)

def SameAsymptotes : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (p : Matrix I J (𝓞 F))
    (s : J → Mark),
    Tendsto (fun j => graphDrop A p (denominator j) (markedBox A s) -
      graphDrop B p (denominator j) (markedBox B s)) atTop (𝓝 0)

variable {A B f}

theorem SameGraphDrops.asymptotes (h : SameGraphDrops A B) : SameAsymptotes A B := by
  intro I J _ _ _ p s
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_fits p] with j hj
  rw [h p _ s hj,sub_self]

theorem cost_from_graph [DecidableEq J] (p : Matrix I J (𝓞 F))
    (hU : IsDefinableFrom A.steps U) (hV : IsDefinableFrom B.steps V)
    (h : Tendsto (fun j => graphDrop A p (denominator j) U -
      graphDrop B p (denominator j) V) atTop (𝓝 0)) :
    cost A p U = cost B p V := by
  have g := h.div_atTop (Real.tendsto_log_atTop.comp grow)
  have slope := (graph_slope A p hU).sub (graph_slope B p hV)
  simp only [Function.comp_apply,sub_div] at g
  have eq := sub_eq_zero.mp (tendsto_nhds_unique slope g)
  have lim := (graph_constant A p hU).add h
  rw [add_zero] at lim
  apply tendsto_nhds_unique _ (graph_constant B p hV)
  apply lim.congr'
  filter_upwards with j
  rw [eq]
  ring

theorem SameAsymptotes.costs (h : SameAsymptotes A B) : EqualCosts A B := by
  classical
  intro I J _ _ p s
  exact cost_from_graph p (marked_definable A s) (marked_definable B s) (h p s)

theorem SamePairings.index_cost (h : SamePairings A B f)
    (p : Matrix I J (𝓞 F)) (hU : IsDefinableFrom A.steps U)
    (hV : IsDefinableFrom B.steps (f.app U)) :
    cost A p U = cost B p (f.app U) := by
  classical
  have g := SameTotals.graph (SamePairings.totals h) p U
  have c := (cost_spec A p hU).2
  have d := (cost_spec B p hV).2
  rw [c.2,d.2] at g
  exact (ENNReal.ofReal_eq_ofReal_iff c.1 d.1).mp g

theorem SamePairings.drop [DecidableEq J] (h : SamePairings A B f)
    (p : Matrix I J (𝓞 F)) (d : ℕ+) (hU : IsDefinableFrom A.steps U)
    (hV : IsDefinableFrom B.steps V) (e : f.app U = V)
    (bound : ∀ i, mass (p i) ≤ (d:ℝ)) :
    graphDrop A p d U = graphDrop B p d V := by
  subst V
  rw [graph_degree A p d hU bound,graph_degree B p d hV bound,
    f.dim_app,SamePairings.index_cost h _ hU hV]

theorem PreservesMarks.box (hf : PreservesMarks A B f) (s : J → Mark) :
    f.app (markedBox A s) = markedBox B s :=
  (f.isLax.map_box _).trans (congrArg Sub.box (funext fun i => hf (s i)))

theorem SamePairings.graphs (h : SamePairings A B f) (hf : PreservesMarks A B f) :
    SameGraphDrops A B := by
  intro I J _ _ _ p d s b
  exact SamePairings.drop h p d (marked_definable A s) (marked_definable B s)
    (PreservesMarks.box hf s) b

theorem graphs_iff_geometry :
    SameGraphDrops A B ↔ ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f :=
  ⟨fun h => costs_iff_geometry.mp (SameAsymptotes.costs (SameGraphDrops.asymptotes h)),
    fun ⟨_,⟨hf,h⟩,_⟩ => SamePairings.graphs h hf⟩

theorem asymptotes_iff_graphs : SameAsymptotes A B ↔ SameGraphDrops A B :=
  ⟨fun h => graphs_iff_geometry.mpr (costs_iff_geometry.mp (SameAsymptotes.costs h)),
    SameGraphDrops.asymptotes⟩

end HeightGeometry.Tower
