import FrameCenter

/-!
# Two disjoint lists determine common variance events

A Borel event readable on either list is a variance event.
The lists need not have the same alphabet sizes. At a
fixed variance the two readings are independent and agree,
so their common probability is zero or one.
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

theorem disjoint_readings {v : ℝ≥0} {C H : Set (ℕ → ℝ)}
    (mc : MeasurableSet C) (mh : MeasurableSet H)
    (d : Disjoint (range a) (range b))
    (agree : slice((take₀(a) ⁻¹' C),v) =ᵐ[γ] slice((take₀(b) ⁻¹' H),v)) :
    (∀ᵐ ω ∂γ, take₀(a) (rescale (v,ω)) ∈ C) ∨
      (∀ᵐ ω ∂γ, take₀(a) (rescale (v,ω)) ∉ C) := by
  let observe (u : ℕ → Site) (z : range u → ℝ) :=
    fun n => Real.sqrt (v:ℝ) * z ⟨u n,n,rfl⟩
  have m (u) : Measurable (observe u) := Measurable.of_eval fun _ =>
    measurable_const.mul (measurable_pi_apply _)
  have ind := (all_independent.indepFun_set _ _ d
    (fun _ => measurable_pi_apply _)).comp (m a) (m b)
  let B := slice((take₀(a) ⁻¹' C),v)
  let T := slice((take₀(b) ⁻¹' H),v)
  have e : γ (B ∩ T) = γ B * γ T := ind.measure_inter_preimage_eq_mul C H mc mh
  have i : B ∩ T =ᵐ[γ] B := by
    filter_upwards [agree] with ω h
    exact and_iff_left_of_imp h.mp
  rw [measure_congr i,← measure_congr (show B =ᵐ[γ] T from agree)] at e
  by_cases z : γ B = 0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp z)
  have x := (ENNReal.mul_eq_left z (measure_ne_top γ B)).mp e.symm
  have mb : MeasurableSet B :=
    measurable_prodMk_left (rescale_measurable
      ((show Measurable take₀(a) from Measurable.of_eval fun _ => measurable_pi_apply _) mc))
  have l : γ Bᶜ = 0 := by rw [measure_compl mb (measure_ne_top γ B),x,measure_univ,tsub_self]
  exact Or.inl (by simpa only [mem_compl_iff,not_not] using! measure_eq_zero_iff_ae_notMem.mp l)

include dis in
theorem common_event {C H : Set (ℕ → ℝ)}
    (mc : MeasurableSet C) (mh : MeasurableSet H)
    (eq : take₀(a) ⁻¹' C =ᵐ[R] take₀(b) ⁻¹' H) :
    ∃ S : Set ℝ≥0, MeasurableSet S ∧ take₀(a) ⁻¹' C =ᵐ[R] observed ⁻¹' S := by
  let B := take₀(a) ⁻¹' C
  let T := take₀(b) ⁻¹' H
  have k (u : ℕ → Site) : Measurable take₀(u) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have mb : MeasurableSet B := k a mc
  have mt : MeasurableSet T := k b mh
  let S := {v : ℝ≥0 | ∀ᵐ ω ∂γ, rescale (v,ω) ∈ B}
  have ms : MeasurableSet S := by
    simp only [S,ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left
      (ν := γ) (rescale_measurable mb.compl)) measurable_const
  have both : ∀ᵐ p ∂μ(ρ), rescale p ∈ B ↔ rescale p ∈ T :=
    ae_of_ae_map rescale_measurable.aemeasurable (μ := μ(ρ)) eq
  have w := (Measure.ae_prod_iff_ae_ae (p := fun p => rescale p ∈ B ↔ rescale p ∈ T)
    ((rescale_measurable mb).iff (rescale_measurable mt))).mp both
  have t : ∀ᵐ p ∂μ(ρ), rescale p ∈ B ↔ p.1 ∈ S := by
    apply (Measure.ae_prod_iff_ae_ae ((rescale_measurable mb).iff (measurable_fst ms))).mpr
    filter_upwards [w] with v hv
    rcases disjoint_readings (v := v) mc mh dis hv with y|n
    · exact y.mono fun _ i => iff_of_true i y
    have z : v ∉ S := fun l =>
      ((show ∀ᵐ ω ∂γ, rescale (v,ω) ∈ B from l).and n).exists.elim fun _ r => r.2 r.1
    exact n.mono fun _ i => iff_of_false i z
  refine ⟨S,ms,?_⟩
  change ∀ᵐ y ∂(μ(ρ)).map rescale, y ∈ B ↔ observed y ∈ S
  erw [ae_map_iff rescale_measurable.aemeasurable
    (mb.iff ((estimate_measurable row₀ V₀) ms))]
  filter_upwards [t,sample_variance ρ binary_injective (fun _ => rfl) binary_weight]
    with p h e
  exact h.trans (iff_of_eq (congrArg (· ∈ S) e.symm))

end HeightGeometry.Frame
