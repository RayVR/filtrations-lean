import BinaryMeasures

/-!
# Nonnegative sums of fixed traces

One measure represents the prices from a finite family of
fixed subspaces, even for overlapping subspaces.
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

variable (least : ∀ C : Sublattice (A.M.Sub Unit), IsClosed (C : Set (A.M.Sub Unit)) →
  (∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn C) → D ≤ C)

local notation "R" => (rescaled ρ : Measure Sites)
local notation "profile(" ξ "," t ")" => (val₀(ξ) ⁻¹' Ici t)

variable {T : A.M.Sub Unit → Set (Site → ℝ)}
  (t : Law D (rescaled ρ) T)
  (steps : ∀ (ξ : Site →₀ ℝ) (s : ℝ),
    T ((A.filtration (ofCoeffs ξ)).step s) =ᵐ[(rescaled ρ : Measure (Site → ℝ))]
      (fun ω : Site → ℝ => Finsupp.linearCombination ℝ ω ξ) ⁻¹' Ici s)
  (onto : ∀ B : Set (Site → ℝ), MeasurableSet B →
    ∃ X ∈ D, T X =ᵐ[(rescaled ρ : Measure (Site → ℝ))] B)
local notation "mix(" ν ")" => (Measure.map rescale (Measure.prod ν γ))
local notation "ρ₀" => (ρ : Measure ℝ≥0)

variable {I J : Type} [Fintype I] [Fintype J]
  (d : D.IsDistributive)
  (U : I → A.M.Sub Unit) (u : I → ℝ)
  (stable : ∀ i, ∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app (U i) = U i)
  (pos : ∀ i, 0 ≤ u i)
local notation "partSum(" u "," U "," V ")" => (∑ i, u i * dim (V ⊓ U i))

include inside closed least law t steps d top bot stable pos in
theorem trace_sums :
    ∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧
      ∀ V ∈ D, ∀ B : Set Sites, MeasurableSet B → T V =ᵐ[R] B →
        Measure.real mix(ν) B = partSum(u,U,V) := by
  choose m le l _ h using fun i =>
    trace_law ρ A inside closed top bot (stable i) law least t steps d
  have finite (i) : IsFiniteMeasure (m i) := isFiniteMeasure_of_le ρ₀ (le i)
  let w (i) := (u i).toNNReal
  let ν := Measure.sum fun i => w i • m i
  have fin : IsFiniteMeasure ν := by
    unfold ν
    rw [Measure.sum_fintype]
    infer_instance
  refine ⟨ν,fin,fun V v B b k => ?_⟩
  have r (i) : Measure.real mix((m i)) B = dim (V ⊓ U i) :=
    (measureReal_congr (k.filter_mono (ae_mono (l i)))).symm.trans (h i V v)
  unfold ν
  rw [Measure.prod_sum_left,Measure.map_sum rescale_measurable.aemeasurable,Measure.real_def,
    Measure.sum_apply _ b,tsum_fintype,ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.prod_smul_left,Measure.map_smul _ rescale_measurable.aemeasurable,_root_.smul_apply]
  change (↑(w i) * mix((m i)) B : ENNReal).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,← Measure.real_def,r]
  exact congrArg (· * _) (Real.coe_toNNReal _ (pos i))

end HeightGeometry.Frame
