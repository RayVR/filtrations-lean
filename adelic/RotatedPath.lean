import BinaryMeasures

/-!
# Rotation as a measurable transformation of a frame

All finite mixing measures are preserved, including
the traces given by invariant subspaces.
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

variable (c : UnitPair)
local notation "rot(" c "," X ")" => (Reduction.app
  (Hom.toReduction (GaussianModel.action G (Symmetry.rotation c))) X)
local notation "path(" c ")" => (fun (ω : Sites) (i : Site) =>
  Finsupp.linearCombination ℝ ω (rotateCoeffs c v(i)))
local notation "in₂(" ν ")" => (Measure.map path(c) mix(ν))

theorem path_measurable : Measurable path(c) :=
  Measurable.of_eval fun _ => Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_pi_apply _)

theorem path_score (ξ : Vec) :
    val₀(ξ) ∘ path(c) = val₀((rotateCoeffs c ξ)) := by
  funext ω
  induction ξ using Finsupp.induction_linear with
  | zero => simp
  | add ξ η h k => simp only [comp_apply,map_add] at h k ⊢; rw [h,k]
  | single i b =>
    have e : Finsupp.single i b = b • v(i) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [comp_apply,Finsupp.linearCombination_single,smul_eq_mul,e,_root_.map_smul,
      _root_.map_smul,smul_eq_mul]

theorem rotation_law (ν : Measure ℝ≥0) [IsFiniteMeasure ν] : in₂(ν) = mix(ν) := by
  apply by_linear_tests
  intro ξ
  have m : Measurable val₀(ξ) :=
    Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
  rw [Measure.map_map m (path_measurable c),path_score,
    trace_projection,trace_projection,siteVariance_rotateCoeffs]

theorem rotated_step (ξ : Vec) (a : ℝ) :
    rot(c,st(ξ,a)) = st((rotateCoeffs c ξ),a) := by
  have e := A.filtration_smul (Symmetry.rotation c) (ofCoeffs ξ)
  rw [rotate_ofCoeffs] at e
  exact congrArg (fun z : A.M.Filtration => z.step a) e.symm

end HeightGeometry.Frame
