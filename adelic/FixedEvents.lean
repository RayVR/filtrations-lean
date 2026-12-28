import FixedSites
import ObservedScale

/-!
# Tail statistics as fixed subspaces

A statistic that uses only sites outside a local permutation
gives two complementary subspaces fixed by that permutation.
-/

noncomputable section
open NumberField Discrete Discrete.PartitionProfile MeasureTheory ProbabilityTheory
  Function Filter Topology
open scoped NNReal
namespace HeightGeometry.Frame
open Mixture FlatLaw
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "Samples" => (ℝ≥0 × (Site → ℝ))
local notation "μ(" ρ ")" => (Measure.prod (↑ρ : Measure ℝ≥0) SiteLaw.law)
local notation "lin(" ξ "," ω ")" => (Finsupp.linearCombination ℝ (Prod.snd ω) ξ)
local notation "scale(" ω ")" => (Real.sqrt (Prod.fst (ω : Samples):ℝ≥0))
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
open Gaussian RankModule
local notation "Vec" => (Site →₀ ℝ)
local notation "Sites" => (Site → ℝ)
local notation "bit" => ((2,0) : Site)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)
open ValuedModule ValuedLattice RealFiltration
  MetricLattice CompleteMetricLattice Set
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (A.M.Sub Unit)} {E : A.M.Sub Unit → Set Ω}
  (h : Law D P E) (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
  (closed : IsClosed (D : Set (A.M.Sub Unit))) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "v(" i ")" => (Finsupp.single i (1:ℝ))
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration G (ofCoeffs u)) t)
local notation "r(" ξ ")" => FlatLaw.read E (GaussianModel.filtration G (ofCoeffs ξ))
local notation "readSite" => (fun ω (i : Site) => r(v(i)) ω)
local notation "Act(" g ")" => (GaussianModel.action G (Symmetry.ofLocalPerm g))
local notation "fixes(" g "," X ")" => (ValuedModule.Reduction.app (Hom.toReduction Act(g)) X = X)
variable (g : LocalPerm) {I : Finset Site} (hg : g.val ∈ localPermsOn I)
  {a : ℕ → Site} (away : ∀ n, a n ∉ I)

include h inside closed top bot hg away

theorem fixed_statistic {B : Set (ℕ → ℝ)} (meas : MeasurableSet B) :
    ∃ X Y : A.M.Sub Unit, X ∈ D ∧ Y ∈ D ∧ fixes(g,X) ∧ fixes(g,Y) ∧
      E X =ᵐ[P] {ω | readSite ω ∘ a ∈ B} ∧ E Y =ᵐ[P] {ω | readSite ω ∘ a ∈ B}ᶜ := by
  obtain ⟨C,e,d,t,b⟩ := fixed_flat A closed top bot g
  have k : Law C P E :=
    ⟨h.1,fun U u V v => h.2 U ((e U).mp u).1 V ((e V).mp v).1⟩
  let f (i : ℕ) := r(v(a i))
  have ok (i : ℕ) (u : ℝ) : ∃ X Y : A.M.Sub Unit, X ∈ C ∧ Y ∈ C ∧
      E X =ᵐ[P] {ω | u ≤ f i ω} ∧ E Y =ᵐ[P] {ω | u ≤ f i ω}ᶜ := by
    have x : st(v(a i),u) ∈ C :=
      (e _).mpr ⟨inside _ _,fixed_step A g hg (away i) 1 u⟩
    have y : (A.filtration (ofCoeffs (-v(a i)))).StepsIn C := by
      intro l
      apply (e _).mpr
      refine ⟨inside _ _,?_⟩
      rw [← Finsupp.single_neg]
      exact fixed_step A g hg (away i) _ _
    obtain ⟨Y,hy,dis,j,_⟩ := Tower.strict_event A d v(a i) u y
    have z := h.level (inside v(a i)) (one G) u
    refine ⟨_,Y,x,hy,z,?_⟩
    refine ((k.complement_iff t b (one G) x hy).mpr ⟨dis,j⟩).trans ?_
    filter_upwards [z] with ω r
    exact not_congr r
  obtain ⟨X,Y,m,n,s,r⟩ := k.borel d t b (one G) f ok meas
  obtain ⟨x,w⟩ := (e X).mp m
  obtain ⟨y,z⟩ := (e Y).mp n
  exact ⟨X,Y,x,y,w,z,s,r⟩

end HeightGeometry.Frame
