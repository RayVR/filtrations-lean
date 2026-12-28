import MaxLayer
import NormalHinge

/-!
# The mean positive part in a scale mixture

Only the first moment of the positive square root occurs.
-/

noncomputable section
open NumberField ValuedModule RankModule MetricLattice ValuedLattice
  CompleteMetricLattice RealFiltration Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
open Gaussian Discrete Discrete.PartitionProfile AdelicModel Branch
  MeasureTheory ProbabilityTheory FlatLaw Mixture
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F) (d : ℕ+)
  {D : Sublattice (A.M.Sub Unit)}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : A.M.Sub Unit → Set Ω} (h : FlatLaw.Law D μ E)
  (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
  (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "r(" ξ ")" => (FlatLaw.read E (GaussianModel.filtration G (ofCoeffs ξ)))
local notation "st(" ξ "," t ")" => (RealFiltration.step (GaussianModel.filtration G (ofCoeffs ξ)) t)
local notation "T" => (Unit ⊕ Unit)
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
local notation "row(" O ")" => (Matrix.of fun (_ : Unit) (_ : T) => (1:O))
local notation "s₀(" g "," ξ ")" => (frame g (ξ,0))
local notation "m(" ξ "," ζ "," ω ")" => (max (r(ξ) ω) (r(ζ) ω))
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))
local notation "bit" => ((2,0):Site)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)
variable (ξ ζ : Site →₀ ℝ) (g : LocalPerm)
local notation "read₀(" s ")" =>
  (lovasz (fun U : (GaussianModel.M G).Sub T => dim (Sub.map row(F) U)) (Windows.input G s))
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "ratio(" ρ ")" => (∫ v : ℝ≥0, Real.sqrt (v:ℝ) ∂(ρ : ProbabilityMeasure ℝ≥0))
local notation "hinge(" ξ ")" => (Real.sqrt (siteVariance ξ/(2*Real.pi)))

theorem sample_hinge :
    (∫ p, max (q(ξ) * sample p) 0 ∂joint ρ) = ratio(ρ) * hinge(ξ) := by
  have e (p : ℝ≥0 × ℝ) :
      max (q(ξ) * sample p) 0 = Real.sqrt (p.1:ℝ) * (q(ξ) * max p.2 0) := by
    rw [sample,mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_zero,
      mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_zero,mul_left_comm]
  have k : (∫ z, max z (0:ℝ) ∂gaussianReal 0 1) = Real.sqrt (1/(2*Real.pi)) := by
    simpa [Lines.normalMax] using Lines.normal_hinge 1
  simp_rw [e]
  rw [joint,integral_prod_mul (fun v : ℝ≥0 => Real.sqrt (v:ℝ)) (fun z : ℝ => q(ξ)*max z 0),
    integral_const_mul,k,← Real.sqrt_mul siteVariance_nonneg,mul_one_div]

variable (law : FrameLaw A (Frame.rescaled ρ))

include h inside law in
theorem mixed_read :
    IdentDistrib r(ξ) (fun p => q(ξ) * sample p) μ (joint ρ) := by
  have t := (h.identified (inside ξ) (Frame.one G) (law ξ)).map_eq
  rw [Measure.map_id,Frame.project] at t
  exact ⟨(h.measurable _).aemeasurable,(sample_measurable.const_mul _).aemeasurable,
    t.trans (Frame.mixed_projection ρ ξ).map_eq.symm⟩

include h inside law in
theorem positive_read :
    (∫ ω, max (r(ξ) ω) 0 ∂μ) = ratio(ρ) * hinge(ξ) := by
  have eq := ((mixed_read A h inside ξ ρ law).comp
    (show Measurable (fun x : ℝ => max x 0) by fun_prop)).integral_eq
  exact eq.trans (sample_hinge ξ ρ)

end HeightGeometry.Tower
