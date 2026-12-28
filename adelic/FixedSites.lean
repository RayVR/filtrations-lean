import BorelEvents
import UniqueVariance

/-!
# A local permutation preserves the remote coordinates

For every site outside its support the permutation preserves
the entire profile of that site with either sign. The fixed
subspaces in the closed flat form a closed sublattice.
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

include hg in
theorem fixed_single {i : Site} (out : i ∉ I) (c : ℝ) :
    g • ofCoeffs (Finsupp.single i c) = ofCoeffs (Finsupp.single i c) := by
  have u : (g⁻¹).val ∈ localPermsOn I := inv_mem hg
  obtain ⟨e,he⟩ := exists_pattern_apply u
  ext t ω ω'
  rw [smul_iff,ofCoeffs_iff,ofCoeffs_iff]
  have z (j : Site) (h : j ∈ I) : (Finsupp.single i c) j = 0 :=
    Finsupp.single_eq_of_ne (fun eq => out (eq ▸ h))
  constructor
  · intro a j l
    by_cases s : j ∈ I
    · rw [z _ s] at l
      have p : pattern I ((g⁻¹).val ω) = pattern I ((g⁻¹).val ω') :=
        funext fun k => a k.val (by rw [z _ k.property]; exact l)
      rw [he,he,e.apply_eq_iff_eq] at p
      exact congrFun p ⟨j,s⟩
    simpa only [apply_eq_of_mem_localPermsOn u _ j s] using a j l
  intro a j l
  by_cases s : j ∈ I
  · rw [z _ s] at l
    have p : pattern I ω = pattern I ω' :=
      funext fun k => a k.val (by rw [z _ k.property]; exact l)
    have b : pattern I ((g⁻¹).val ω) = pattern I ((g⁻¹).val ω') := by rw [he,he,p]
    exact congrFun b ⟨j,s⟩
  rw [apply_eq_of_mem_localPermsOn u _ j s,apply_eq_of_mem_localPermsOn u _ j s]
  exact a j l


include closed top bot in
theorem fixed_flat :
    ∃ C : Sublattice (A.M.Sub Unit),
      (∀ U, U ∈ C ↔ U ∈ D ∧ fixes(g,U)) ∧
      IsClosed (C : Set (A.M.Sub Unit)) ∧ ⊤ ∈ C ∧ ⊥ ∈ C := by
  let f : A.M.Sub Unit → A.M.Sub Unit := (Act(g)).app
  have s : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun U V => by
    simpa using (Act(g)).dist_app_le U V
  let C : Sublattice (A.M.Sub Unit) := ⟨{U | U ∈ D ∧ f U = U},
    fun U x V y => ⟨D.sup_mem x.1 y.1,((Act(g)).app_sup U V).trans (congrArg₂ (· ⊔ ·) x.2 y.2)⟩,
    fun U x V y => ⟨D.inf_mem x.1 y.1,((Act(g)).app_inf U V).trans (congrArg₂ (· ⊓ ·) x.2 y.2)⟩⟩
  exact ⟨C,fun U => Iff.rfl,closed.inter (isClosed_eq s.continuous continuous_id),
    ⟨top,(Act(g)).app_top⟩,⟨bot,(Act(g)).app_bot⟩⟩

include hg in
theorem fixed_step {i : Site} (out : i ∉ I) (c t : ℝ) :
    fixes(g,st(Finsupp.single i c,t)) := by
  have e := A.filtration_smul (Symmetry.ofLocalPerm g) (ofCoeffs (Finsupp.single i c))
  change A.filtration (g • ofCoeffs (Finsupp.single i c)) = _ at e
  rw [fixed_single g hg out] at e
  exact congrArg (fun x : A.M.Filtration => x.step t) e.symm

end HeightGeometry.Frame
