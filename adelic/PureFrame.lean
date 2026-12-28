import CentralVariance

/-!
# A model without a nontrivial invariant direct sum is Gaussian

Only the event of variances above their mean is needed.
This is a sufficient criterion. The converse would require
control of the geometry outside a single frame.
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
variable (i : Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ)
  (e : (∫ v : ℝ≥0, (v:ℝ) ∂ρ) = 1)
local notation "R" => (ρ : Measure ℝ≥0)

include i e in
theorem constant_variance
    (flat : (R).real (Ioi 1) = 0 ∨ (R).real (Ioi 1) = 1) :
    (ρ : Measure ℝ≥0) = Measure.dirac 1 := by
  have hi : Integrable (fun _ : ℝ≥0 => (1:ℝ)) ρ := integrable_const _
  have eq : (fun v : ℝ≥0 => (v:ℝ)) =ᵐ[R] fun _ => (1:ℝ) := by
    rcases flat with z | o
    · have u : ∀ᵐ v : ℝ≥0 ∂R, ¬ 1 < v :=
        ae_iff.mpr (by simpa using! ((measureReal_eq_zero_iff (s := Ioi 1) (μ := R)).mp z))
      have nn : 0 ≤ᵐ[R] (fun v : ℝ≥0 => 1 - (v:ℝ)) := by
        filter_upwards [u] with v hv
        exact sub_nonneg.mpr (by exact_mod_cast le_of_not_gt hv)
      have m := (integral_eq_zero_iff_of_nonneg_ae nn (hi.sub i)).mp
        (by rw [integral_sub hi i,e,integral_const,probReal_univ,one_smul,sub_self])
      filter_upwards [m] with v hv
      exact (sub_eq_zero.mp hv).symm
    have j : (R).real (Ioi 1)ᶜ = 0 := by
      rw [measureReal_compl measurableSet_Ioi,probReal_univ,o,sub_self]
    have u : ∀ᵐ v : ℝ≥0 ∂R, 1 < v := ae_iff.mpr ((measureReal_eq_zero_iff (s := (Ioi 1)ᶜ) (μ := R)).mp j)
    have nn : 0 ≤ᵐ[R] (fun v : ℝ≥0 => (v:ℝ) - 1) := by
      filter_upwards [u] with v hv
      exact sub_nonneg.mpr (by exact_mod_cast hv.le)
    have m := (integral_eq_zero_iff_of_nonneg_ae nn (i.sub hi)).mp
      (by rw [integral_sub i hi,e,integral_const,probReal_univ,one_smul,sub_self])
    filter_upwards [m] with v hv
    exact sub_eq_zero.mp hv
  have k : id =ᵐ[R] (fun _ => (1:ℝ≥0)) := eq.mono fun _ h => NNReal.eq h
  simpa only [Measure.map_const,measure_univ,one_smul,Measure.map_id] using Measure.map_congr k

theorem rescaled_normal (eq : (ρ : Measure ℝ≥0) = Measure.dirac 1) :
    (rescaled ρ : Measure Sites) = SiteLaw.law := by
  change (μ(ρ)).map rescale = _
  rw [eq,Measure.dirac_prod,Measure.map_map rescale_measurable (by fun_prop)]
  have s : rescale ∘ Prod.mk 1 = id := by
    funext x i
    simp [rescale]
  rw [s,Measure.map_id]

theorem pure_frame
    (pure : ∀ X Y : A.M.Sub Unit, X ⊓ Y = ⊥ → X ⊔ Y = ⊤ →
      (∀ g : LocalPerm, fixes(g,X) ∧ fixes(g,Y)) →
      (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (n : ℕ) [NeZero n],
        ((A.lattices v).reduction n).app X ⊓ ((A.lattices v).reduction n).app Y = ⊥ ∧
        ((A.lattices v).reduction n).app X ⊔ ((A.lattices v).reduction n).app Y = ⊤) →
      (∀ {I : Type} [Fintype I] (U : A.M.Sub I), part(U,X) ⊔ part(U,Y) = U) →
      dim X = 0 ∨ dim X = 1) :
    Tower.FrameLaw A SiteLaw.law := by
  obtain ⟨ρ,i,e,h⟩ := frame_exists A
  obtain ⟨X,Y,u,v,m,a,l,b⟩ := central_variance ρ A h (measurableSet_Ioi (a := 1))
  have r := pure X Y u v a l b
  rw [m] at r
  rwa [rescaled_normal ρ (constant_variance ρ i e r)] at h

end HeightGeometry.Frame
