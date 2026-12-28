import TraceSums

/-!
# Reading weighted ranks at one bit

For arbitrary invariant subspaces compare finite positive
sums of their intersection ranks. Agreement at the closed
thresholds of one bit implies agreement in the whole frame.
If at least one subspace lies in the frame, its individual
readings even determine it among all invariant subspaces.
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

variable (V : J → A.M.Sub Unit) (v : J → ℝ)
  (stable' : ∀ j, ∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app (V j) = V j)
  (pos' : ∀ j, 0 ≤ v j)

include inside closed top bot least d

include stable pos stable' pos' in
theorem binary_traces
    (eq : ∀ a : ℝ, partSum(u,U,st(std,a)) = partSum(v,V,st(std,a))) :
    ∀ Z ∈ D, partSum(u,U,Z) = partSum(v,V,Z) := by
  obtain ⟨σ,_,_,w⟩ := frame_exists A
  obtain ⟨Ω,m,P,E,h⟩ := representation d top bot (one G)
  obtain ⟨T,t,s,_,_⟩ := site_representation σ A h inside closed top bot w least
  obtain ⟨ν,i,r⟩ := trace_sums σ A inside closed top bot w least t s d U u stable pos
  obtain ⟨η,j,l⟩ := trace_sums σ A inside closed top bot w least t s d V v stable' pos'
  have k : mix(ν) = mix(η) := by
    apply binary_measures
    intro a
    have e : MeasurableSet profile(std,a) := Tower.measurable_std measurableSet_Ici
    exact (r _ (inside std a) _ e (s std a)).trans
      ((eq a).trans (l _ (inside std a) _ e (s std a)).symm)
  intro Z z
  rw [← r Z z _ (t.1 Z) (Eventually.of_forall fun _ => Iff.rfl),← l Z z _ (t.1 Z) (Eventually.of_forall fun _ => Iff.rfl),k]

include fixed in
theorem binary_fixed {Y : A.M.Sub Unit}
    (fy : ∀ g : LocalPerm, fixes(g,Y))
    (eq : ∀ a : ℝ, dim (st(std,a) ⊓ X) = dim (st(std,a) ⊓ Y)) :
    ∀ Z ∈ D, dim (Z ⊓ X) = dim (Z ⊓ Y) := by
  have k := binary_traces A inside closed top bot least d (fun _ : Unit => X) (fun _ => 1)
    (fun _ => fixed) (fun _ => zero_le_one) (fun _ : Unit => Y) (fun _ => 1)
    (fun _ => fy) (fun _ => zero_le_one) (fun a => by simpa using eq a)
  simpa using k

include fixed x in
theorem binary_identifies {Y : A.M.Sub Unit}
    (fy : ∀ g : LocalPerm, fixes(g,Y))
    (eq : ∀ a : ℝ, dim (st(std,a) ⊓ X) = dim (st(std,a) ⊓ Y)) : X = Y := by
  have a := binary_fixed A inside closed top bot fixed least d fy eq
  have k := a X x
  have l := a ⊤ top
  rw [inf_idem] at k
  rw [top_inf_eq,top_inf_eq] at l
  have u : X ⊓ Y = X := eq_of_le_of_val_le inf_le_left k.le
  have w : X ⊓ Y = Y := eq_of_le_of_val_le inf_le_right (l.symm.trans k).le
  exact u.symm.trans w

end HeightGeometry.Frame
