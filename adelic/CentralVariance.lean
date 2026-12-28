import VarianceEvents
import SplitDimensions
import ReductionFlat

/-!
# The random variance gives central summands

Local invariance extends the decomposition to all marked steps.
The modular identity and density then give the decomposition
for every subspace in every finite power.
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
local notation "V₀" => (SiteLaw.weight bit)
local notation "row₀" => (fun i : ℕ => ((2,i) : Site))
local notation "Z₀" => observed(row₀,V₀)
variable {S : Set ℝ≥0} (meas : MeasurableSet S)
local notation "part(" U "," X ")" => (U ⊓ ValuedModule.Sub.pow X _)
variable {X Y : A.M.Sub Unit}
  (dis : D.IsDistributive) (x : X ∈ D) (y : Y ∈ D)
  (away : X ⊓ Y = ⊥) (cover : X ⊔ Y = ⊤)
  (fixed : ∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app X = X ∧
    (A.action (Symmetry.ofLocalPerm g)).app Y = Y)

include inside dis x y cover fixed in
theorem split_steps (Z : A.M.Sub Unit) (seed : Z ∈ A.steps) :
    (Z ⊓ X) ⊔ (Z ⊓ Y) = Z := by
  obtain ⟨⟨u,t⟩,rfl⟩ := seed
  obtain ⟨g,ξ,rfl⟩ := u.exists_eq
  have e : (st(ξ,t) ⊓ X) ⊔ (st(ξ,t) ⊓ Y) = st(ξ,t) := by
    rw [← dis _ (inside ξ t) _ x _ y,cover,inf_top_eq]
  have k := congrArg (fun U => (Act(g)).app U) e
  have l : (Act(g)).app st(ξ,t) = (A.filtration (g • ofCoeffs ξ)).step t :=
    congrArg (fun v : A.M.Filtration => v.step t)
      (A.filtration_smul (Symmetry.ofLocalPerm g) (ofCoeffs ξ)).symm
  rw [(Act(g)).app_sup,(Act(g)).app_inf,(Act(g)).app_inf,(fixed g).1,(fixed g).2,l] at k
  exact k

include inside dis x y away cover fixed in
theorem central_split : ∀ {I : Type} [Fintype I] (U : A.M.Sub I), part(U,X) ⊔ part(U,Y) = U := by
  intro I _ U
  have c : IsClosed {V : A.M.Sub I | part(V,X) ⊔ part(V,Y) = V} :=
    isClosed_eq (by fun_prop) continuous_id
  exact closure_minimal (fun T hT => split_definable away cover T
    (split_steps A inside dis x y cover fixed) hT) c (A.dense I U)

include law meas in
theorem central_variance :
    ∃ X Y : A.M.Sub Unit, X ⊓ Y = ⊥ ∧ X ⊔ Y = ⊤ ∧ dim X = (ρ : Measure ℝ≥0).real S ∧
      (∀ g : LocalPerm, fixes(g,X) ∧ fixes(g,Y)) ∧
      (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (n : ℕ) [NeZero n],
        ((A.lattices v).reduction n).app X ⊓ ((A.lattices v).reduction n).app Y = ⊥ ∧
        ((A.lattices v).reduction n).app X ⊔ ((A.lattices v).reduction n).app Y = ⊤) ∧
      ∀ {I : Type} [Fintype I] (U : A.M.Sub I), part(U,X) ⊔ part(U,Y) = U := by
  obtain ⟨D,dd,dc,t,b,all,red⟩ := Tower.reduction_flat A
  obtain ⟨Ω,m,P,E,h⟩ := representation dd t b (one G)
  obtain ⟨X,Y,x,y,_,_,a,c,r,f⟩ := variance_event ρ A h all dc t b law meas
  refine ⟨X,Y,a,c,r,f,?_,central_split A all dd x y a c f⟩
  intro v n _
  rw [← (red v n X x Y y).2,← (red v n X x Y y).1,a,c]
  simp

end HeightGeometry.Frame
