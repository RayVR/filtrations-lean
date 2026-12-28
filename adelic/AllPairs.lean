import PairExpectation
import MixedHinge
import UniqueVariance

/-!
# A two-column formula for every adelic model

When each direction admits a common frame, the two frame
choices need not be equal. Each makes one contribution to
the price. The common factor is the mean of the scale.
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

variable (law : FrameLaw A (Frame.rescaled ρ))

include law in
theorem common_pair :
    read₀(pairOf s₀(g,ξ) s₀(g,ζ)) = ratio(ρ) * hinge((ξ-ζ)) := by
  obtain ⟨Ω,m,P,D,E,h,t,b,all⟩ := Frame.flat_law A.toGaussianModel
  let Z (u : Site →₀ ℝ) := FlatLaw.read E (A.filtration (ofCoeffs u))
  have e : (fun ω => max (Z ξ ω) (Z ζ ω)) =ᵐ[(P : Measure Ω)]
      fun ω => max (Z (ξ-ζ) ω) 0 + Z ζ ω := by
    have r := read_add A all h (ξ-ζ) ζ
    rw [sub_add_cancel] at r
    filter_upwards [r] with ω w
    dsimp only [Z]
    rw [w,← max_add_add_right,zero_add]
  have i : Integrable (fun ω => max (Z (ξ-ζ) ω) 0) (P : Measure Ω) :=
    (h.integrable (all (ξ-ζ)) (Frame.one G) t b).sup (integrable_const 0)
  have j : Integrable (Z ζ) (P : Measure Ω) := h.integrable (all ζ) (Frame.one G) t b
  rw [pair_expectation A h all t b,integral_congr_ae e,integral_add i j]
  exact (congrArg₂ (· + ·) (positive_read A h all _ ρ law) (read_mean_zero A h all t b _)).trans
    (add_zero _)

variable (f : T → LocalPerm) (z : T → Vec)
  {u w : LocalPerm} {α β α' β' : Site →₀ ℝ}
  (fw : frames f z = pairOf s₀(u,α) s₀(u,β))
  (bw : frames f (-z) = pairOf s₀(w,α') s₀(w,β'))

include law fw bw in
theorem two_frame_formula :
    arithmeticSweep A row(𝓞 F) d f z =
      Real.log d * (ratio(ρ) * hinge((α-β)) + ratio(ρ) * hinge((α'-β'))) := by
  rw [compatible_pair A d f z fw bw,(field_integral A row(𝓞 F) f z sum_onto).2,fw,bw]
  have e : (row(𝓞 F)).mapAlgebraMap F = row(F) := by ext; simp [Matrix.mapAlgebraMap]
  rw [e,common_pair A _ _ _ ρ law,common_pair A _ _ _ ρ law]

end HeightGeometry.Tower
