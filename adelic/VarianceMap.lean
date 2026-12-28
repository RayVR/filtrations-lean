import NearestFrame

/-!
# Borel sets of the variance

Modulo null sets, these Borel sets are exactly the invariant
elements in a single frame. The map into the model preserves
intersections, complements and mass.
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

variable {ν : Measure ℝ≥0} [IsFiniteMeasure ν] (le : ν ≤ (ρ : Measure ℝ≥0))
  (d : D.IsDistributive)
  (code : ∀ X ∈ D, (∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app X = X) ↔
    ∃ S : Set ℝ≥0, MeasurableSet S ∧
      T X =ᵐ[(rescaled ρ : Measure (Site → ℝ))] observed ⁻¹' S)
local notation "obs(" S ")" => (observed ⁻¹' S)
local notation "W" => (A.M.Sub Unit)

include t onto code top bot in
theorem variance_boolean :
    ∃ Z : Set ℝ≥0 → W,
      (∀ S, MeasurableSet S → Z S ∈ D ∧ (∀ g : LocalPerm, fixes(g,(Z S))) ∧
        T (Z S) =ᵐ[R] obs(S) ∧ dim (Z S) = Measure.real ρ₀ S ∧ IsCompl (Z S) (Z Sᶜ)) ∧
      (∀ S B, MeasurableSet S → MeasurableSet B → Z (S ∩ B) = Z S ⊓ Z B) ∧
      (∀ X ∈ D, (∀ g : LocalPerm, fixes(g,X)) → ∃ S, MeasurableSet S ∧ X = Z S) := by
  have choice (S : Set ℝ≥0) : ∃ U ∈ D, MeasurableSet S → T U =ᵐ[R] obs(S) := by
    by_cases s : MeasurableSet S
    · obtain ⟨U,u,e⟩ := onto _ ((estimate_measurable row₀ V₀) s)
      exact ⟨U,u,fun _ => e⟩
    exact ⟨⊥,bot,fun m => (s m).elim⟩
  choose Z z h using choice
  refine ⟨Z,fun S s => ⟨z S,(code _ (z S)).mpr ⟨S,s,h S s⟩,h S s,?_,?_⟩,?_,?_⟩
  · have a := observed_variance ρ binary_injective (fun _ => rfl) binary_weight
    exact (t.mass (z S)).symm.trans ((measureReal_congr (h S s)).trans (by
      rw [← a,Measure.real_def,Measure.real_def,
        Measure.map_apply (estimate_measurable row₀ V₀) s]))
  · have e : T (Z Sᶜ) =ᵐ[R] (T (Z S))ᶜ := by
      filter_upwards [h Sᶜ s.compl,h S s] with ω a b
      exact a.trans (not_congr b.symm)
    obtain ⟨l,r⟩ := (t.complement_iff top bot (one G) (z S) (z Sᶜ)).mp e
    exact IsCompl.of_eq l r
  · intro S B s b
    apply t.faithful (z _) (D.inf_mem (z _) (z _))
    filter_upwards [h _ (s.inter b),h S s,h B b,t.inf (z S) (z B)] with ω a l r q
    exact a.trans ((and_congr l.symm r.symm).trans q.symm)
  intro X x k
  obtain ⟨S,s,m⟩ := (code X x).mp k
  exact ⟨S,s,t.faithful x (z S) (m.trans (h S s).symm)⟩

end HeightGeometry.Frame
