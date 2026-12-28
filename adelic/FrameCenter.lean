import FrameRepresentation
import PureFrame

/-!
# The fixed part of one generated frame

The fixed elements are exactly the events of the common
variance. Each gives a central splitting of all powers and
all local reductions. Triviality of the fixed part of the
frame is equivalent to the ordinary Gaussian law.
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

local notation "part(" U "," X ")" => (U ⊓ ValuedModule.Sub.pow X _)

include inside closed least top bot h law in
theorem fixed_split (x : X ∈ D) (fixed : ∀ g : LocalPerm, fixes(g,X)) :
    ∃ Y ∈ D, X ⊓ Y = ⊥ ∧ X ⊔ Y = ⊤ ∧ (∀ g : LocalPerm, fixes(g,Y)) ∧
      (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (n : ℕ) [NeZero n],
        ((A.lattices v).reduction n).app X ⊓ ((A.lattices v).reduction n).app Y = ⊥ ∧
        ((A.lattices v).reduction n).app X ⊔ ((A.lattices v).reduction n).app Y = ⊤) ∧
      ∀ {I : Type} [Fintype I] (U : A.M.Sub I), part(U,X) ⊔ part(U,Y) = U := by
  obtain ⟨B,b,e⟩ := generated_events A h inside closed least x
  obtain ⟨S,m,k⟩ := fixed_visible ρ A h inside law x fixed b e
  obtain ⟨U,Y,u,y,z,_,r,v,_,f⟩ := variance_event ρ A h inside closed top bot law m
  rw [h.faithful x u (k.trans z.symm)]
  obtain ⟨C,d,c,_,_,s,red⟩ := Tower.reduction_flat A
  have a : U ∈ C := least C c s u
  have l : Y ∈ C := least C c s y
  refine ⟨Y,y,r,v,fun g => (f g).2,?_,central_split A s d a l r v f⟩
  intro w n _
  rw [← (red w n U a Y l).2,← (red w n U a Y l).1,r,v]
  simp

include inside closed least top bot in
theorem gaussian_iff (d : D.IsDistributive) :
    Tower.FrameLaw A SiteLaw.law ↔
      ∀ X ∈ D, (∀ g : LocalPerm, fixes(g,X)) → dim X = 0 ∨ dim X = 1 := by
  obtain ⟨Ω,m,P,E,h⟩ := representation d top bot (one G)
  obtain ⟨σ,i,j,w⟩ := frame_exists A
  constructor
  · intro g X x f
    obtain ⟨B,b,e⟩ := generated_events A h inside closed least x
    obtain ⟨S,k,r⟩ := fixed_visible σ A h inside w x f b e
    have q : (σ : Measure ℝ≥0) = Measure.dirac 1 := by
      let τ : ProbabilityMeasure ℝ≥0 := ⟨Measure.dirac 1,inferInstance⟩
      rw [variance_unique A w (σ := τ) (by rwa [rescaled_normal τ rfl])]
      rfl
    have u : dim X = (σ : Measure ℝ≥0).real S :=
      (h.mass x).symm.trans ((measureReal_congr r).trans (variance_mass σ A h inside w k))
    rw [u,q,Measure.real_def,Measure.dirac_apply' _ k]
    by_cases s : 1 ∈ S <;> simp [s]
  intro z
  obtain ⟨X,_,x,_,_,_,_,_,p,k⟩ :=
    variance_event σ A h inside closed top bot w (measurableSet_Ioi (a := 1))
  have r := z X x fun g => (k g).1
  rw [p] at r
  rwa [rescaled_normal σ (constant_variance σ i j r)] at w

include law in
theorem frame_center :
    ∃ (D : Sublattice (A.M.Sub Unit)) (T : A.M.Sub Unit → Set Sites),
      D.IsDistributive ∧ IsClosed (D : Set (A.M.Sub Unit)) ∧ ⊤ ∈ D ∧ ⊥ ∈ D ∧
      (∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D) ∧
      (∀ C : Sublattice (A.M.Sub Unit), IsClosed (C : Set (A.M.Sub Unit)) →
        (∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn C) → D ≤ C) ∧
      Law D R T ∧ (∀ ξ t, T st(ξ,t) =ᵐ[R] profile(ξ,t)) ∧
      (∀ B : Set Sites, MeasurableSet B → ∃ X ∈ D, T X =ᵐ[R] B) ∧
      (∀ X ∈ D, (∀ g : LocalPerm, fixes(g,X)) ↔
        ∃ S : Set ℝ≥0, MeasurableSet S ∧ T X =ᵐ[R] observed ⁻¹' S) := by
  obtain ⟨D,d,c,t,b,s,l⟩ := minimal_flat A
  obtain ⟨Ω,m,P,E,h⟩ := representation d t b (one G)
  obtain ⟨T,u⟩ := site_representation ρ A h s c t b law l
  exact ⟨D,T,d,c,t,b,s,l,u⟩

end HeightGeometry.Frame
