import InvariantRanks

/-!
# Inside a frame, every invariant event is a variance event

For a visible event, restrict the frame law to the event.
Its conditional Gaussian distribution must assign that event
full mass. The variances with this property give the event.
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

local notation "Vec" => (Site →₀ ℝ)
local notation "Sites" => (Site → ℝ)
local notation "bit" => ((2,0) : Site)
local notation "V₀" => (SiteLaw.weight bit)
local notation "row₀" => (fun i : ℕ => ((2,i) : Site))
local notation "observed" => (fun ω : Sites => varianceOf V₀ (ω ∘ row₀))
local notation "val₀(" ξ ")" => (fun ω : Sites => Finsupp.linearCombination ℝ ω ξ)
open Set

local notation "pick(" i ")" => (slot Nat.pairEquiv.toEmbedding i)
local notation "sites(" i ")" => (relabelSite pick(i))
local notation "block(" i ")" => (fun ω : Sites => ω ∘ sites(i))
local notation "γ" => (SiteLaw.law)
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
open Gaussian RankModule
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

variable {X : A.M.Sub Unit} (x : X ∈ D)
  (fixed : ∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app X = X)
local notation "marked(" X ")" => (Measure.map readSite (Measure.restrict P (E X)))
local notation "Z₀" => (observed ∘ readSite)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)

variable (law : Tower.FrameLaw A (rescaled ρ))

include h inside law

theorem fixed_visible (x : X ∈ D) (fixed : ∀ g : LocalPerm, fixes(g,X))
    {B : Set Sites} (mb : MeasurableSet B) (matchB : E X =ᵐ[P] readSite ⁻¹' B) :
    ∃ S : Set ℝ≥0, MeasurableSet S ∧ E X =ᵐ[P] Z₀ ⁻¹' S := by
  let S := {v : ℝ≥0 | ∀ᵐ ω ∂γ, rescale (v,ω) ∈ B}
  have ms : MeasurableSet S := by
    simp only [S,ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left
      (ν := γ) (rescale_measurable mb.compl)) measurable_const
  have mz : Measurable Z₀ := (estimate_measurable row₀ V₀).comp (coord_measurable A h)
  have cover : ∀ᵐ y ∂marked(X), y ∈ B := by
    erw [ae_map_iff (coord_measurable A h).aemeasurable mb,ae_restrict_iff' (h.1 X)]
    exact matchB.mono fun _ e => e.mp
  erw [marked_mixture ρ A h inside x fixed law,ae_map_iff rescale_measurable.aemeasurable mb,
    Measure.ae_prod_iff_ae_ae (rescale_measurable mb),ae_map_iff mz.aemeasurable ms,
    ae_restrict_iff' (h.1 X)] at cover
  have inv : ∀ᵐ y ∂(rescaled ρ : Measure Sites), observed y ∈ S → y ∈ B := by
    have mS := (estimate_measurable row₀ V₀) ms
    change ∀ᵐ y ∂(μ(ρ)).map rescale, _
    erw [ae_map_iff rescale_measurable.aemeasurable (mS.imp mb)]
    have u : ∀ᵐ y ∂μ(ρ), y.1 ∈ S → rescale y ∈ B := by
      apply (Measure.ae_prod_iff_ae_ae ((measurable_fst ms).imp (rescale_measurable mb))).mpr
      refine Eventually.of_forall fun v => ?_
      by_cases a : v ∈ S
      · exact (show ∀ᵐ ω ∂γ, rescale (v,ω) ∈ B from a).mono fun _ b _ => b
      exact Eventually.of_forall fun _ e => (a e).elim
    filter_upwards [u,sample_variance ρ binary_injective (fun _ => rfl) binary_weight]
      with y c d
    change observed (rescale y) = y.1 at d
    exact fun a => c (Eq.mp (congrArg (· ∈ S) d) a)
  rw [← coord_distribution ρ A h inside law] at inv
  refine ⟨S,ms,?_⟩
  filter_upwards [cover,matchB,ae_of_ae_map (coord_measurable A h).aemeasurable inv]
    with ω c e a
  exact ⟨c,fun b => e.mpr (a b)⟩

include closed top bot in
theorem visible_iff (x : X ∈ D)
    {B : Set Sites} (mb : MeasurableSet B) (matchB : E X =ᵐ[P] readSite ⁻¹' B) :
    (∀ g : LocalPerm, fixes(g,X)) ↔
      ∃ S : Set ℝ≥0, MeasurableSet S ∧ E X =ᵐ[P] Z₀ ⁻¹' S := by
  refine ⟨fun f => fixed_visible ρ A h inside law x f mb matchB,?_⟩
  rintro ⟨S,ms,e⟩ g
  obtain ⟨Y,_,y,_,u,_,_,_,_,k⟩ := variance_event ρ A h inside closed top bot law ms
  rw [h.faithful x y (e.trans u.symm)]
  exact (k g).1

end HeightGeometry.Frame
