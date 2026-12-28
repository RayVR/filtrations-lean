import ListLattice

/-!
# Recover the fixed part of a frame by an intersection

Use only the steps on two disjoint lists. Each list needs
infinitely many sites of one nonzero weight. The intersection
of the two generated lattices is the full fixed part.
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

variable {a b : ℕ → Site} (dis : Disjoint (range a) (range b))
local notation "take₀(" a ")" => (fun x : Sites => x ∘ a)
local notation "slice(" B "," v ")" => (Prod.mk v ⁻¹' (rescale ⁻¹' B))

local notation "single₀(" a "," i "," c ")" => (Finsupp.single (a i) (c:ℝ))
local notation "steps(" a "," i "," c "," C ")" =>
  (RealFiltration.StepsIn (GaussianModel.filtration G (ofCoeffs single₀(a,i,c))) C)
local notation "points(" a ")" => (take₀(a) ∘ readSite)

variable {q r : ℝ≥0} (inj : Injective a) (size : ∀ i, SiteLaw.weight (a i) = q)
  (pos : 0 < q)

include h inside closed law inj size pos in
theorem variance_in_list (x : X ∈ D) {S : Set ℝ≥0} (m : MeasurableSet S)
    (e : E X =ᵐ[P] Z₀ ⁻¹' S) :
    (∀ C : Sublattice (A.M.Sub Unit), IsClosed (C : Set (A.M.Sub Unit)) →
        (∀ (i : ℕ) (c : ℝ), steps(a,i,c,C)) → X ∈ C) := by
  apply (list_generated A h inside closed).mpr
  refine ⟨x,_,(variance_measurable q) m,?_⟩
  have v := variance_independent_of_list ρ A h inside law binary_injective (fun i => rfl)
    binary_weight inj size pos
  filter_upwards [v,e] with ω w z
  exact z.trans (iff_of_eq (congrArg (· ∈ S) w))

include dis inside closed least top bot inj size pos in
theorem two_lists (d : D.IsDistributive)
    (inj' : Injective b) (size' : ∀ i, SiteLaw.weight (b i) = r) (pos' : 0 < r) :
    (X ∈ D ∧ ∀ g : LocalPerm, fixes(g,X)) ↔
      (∀ C : Sublattice (A.M.Sub Unit), IsClosed (C : Set (A.M.Sub Unit)) →
        (∀ (i : ℕ) (c : ℝ), steps(a,i,c,C)) → X ∈ C) ∧
      (∀ C : Sublattice (A.M.Sub Unit), IsClosed (C : Set (A.M.Sub Unit)) →
        (∀ (i : ℕ) (c : ℝ), steps(b,i,c,C)) → X ∈ C) := by
  obtain ⟨Ω,m,P,E,h⟩ := representation d top bot (one G)
  obtain ⟨σ,_,_,w⟩ := frame_exists A
  constructor
  · rintro ⟨x,f⟩
    obtain ⟨B,u,p⟩ := generated_events A h inside closed least x
    obtain ⟨S,s,k⟩ := fixed_visible σ A h inside w x f u p
    exact ⟨variance_in_list σ A h inside closed w inj size pos x s k,
      variance_in_list σ A h inside closed w inj' size' pos' x s k⟩
  rintro ⟨c,l⟩
  obtain ⟨x,B,u,p⟩ := (list_generated A h inside closed (a := a) (X := X)).mp c
  obtain ⟨_,T,v,k⟩ := (list_generated A h inside closed (a := b) (X := X)).mp l
  have j (g : ℕ → Site) : Measurable take₀(g) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have ab := (pullback_events σ A h inside w (j a u) (j b v)).mpr (p.symm.trans k)
  obtain ⟨S,s,z⟩ := common_event σ dis u v ab
  refine ⟨x,(visible_iff σ A h inside closed top bot w x (j a u) p).mpr ⟨S,s,?_⟩⟩
  exact p.trans ((pullback_events σ A h inside w (j a u)
    ((estimate_measurable row₀ V₀) s)).mp z)

end HeightGeometry.Frame
