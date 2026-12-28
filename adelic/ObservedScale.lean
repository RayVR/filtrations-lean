import UniqueVariance

/-!
# The same variance on every infinite set of sites

Compare the measurements in the probability space for the flat.
They are equal almost surely, even for disjoint lists.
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
variable (law : Tower.FrameLaw A (rescaled ρ))
  {a : ℕ → Site} {q : ℝ≥0} (inj : Injective a) (size : ∀ i, SiteLaw.weight (a i) = q)
  (pos : 0 < q)
local notation "B(" a "," q ")" => (fun ω : Sites => varianceOf q (ω ∘ a))
local notation "observed(" a "," q ")" => (B(a,q) ∘ readSite)

include h in
omit [IsProbabilityMeasure P] in
theorem coord_measurable : Measurable readSite := Measurable.of_eval fun _ => h.measurable _

include h inside law in
theorem coord_distribution :
    P.map readSite = (rescaled ρ : Measure Sites) := by
  refine IsProjectiveLimit.unique (α := fun _ : Site => ℝ)
    (P := fun s => (rescaled ρ : Measure Sites).map s.restrict) ?_ (fun _ => rfl)
  intro s
  have e := Tower.joint_scores A inside h (fun i : s => v(i.val)) law
  have m : Measurable (s.restrict (π := fun _ : Site => ℝ)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [Measure.map_map m (coord_measurable A h)]
  simpa only [Finsupp.linearCombination_single,one_smul] using! e.map_eq

theorem estimate_measurable (a : ℕ → Site) (q : ℝ≥0) :
    Measurable B(a,q) :=
  (variance_measurable q).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

include h inside law inj size pos

theorem variance_distribution :
    P.map observed(a,q) = (ρ : Measure ℝ≥0) := by
  rw [← Measure.map_map (estimate_measurable a q) (coord_measurable A h),
    coord_distribution ρ A h inside law,observed_variance ρ inj size pos]

theorem variance_independent_of_list {b : ℕ → Site} {w : ℝ≥0}
    (inj' : Injective b) (size' : ∀ i, SiteLaw.weight (b i) = w) (pos' : 0 < w) :
    observed(a,q) =ᵐ[P] observed(b,w) := by
  apply ae_of_ae_map (coord_measurable A h).aemeasurable
    (p := fun ω => B(a,q) ω = B(b,w) ω)
  rw [coord_distribution ρ A h inside law]
  change ∀ᵐ ω ∂(μ(ρ)).map rescale, B(a,q) ω = B(b,w) ω
  rw [ae_map_iff rescale_measurable.aemeasurable
    (measurableSet_eq_fun (estimate_measurable a q) (estimate_measurable b w))]
  exact (sample_variance ρ inj size pos).trans (sample_variance ρ inj' size' pos').symm

end HeightGeometry.Frame
