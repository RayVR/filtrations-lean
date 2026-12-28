import AbsoluteSlope
import ModelRange

/-!
# One row at one modulus determines all common-frame measurements

Only the shift of a single reference varies.
The left difference quotient also reads an atom at zero.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
variable {J : Type} [Fintype J] (d : ℕ+)
open AdelicModel Tensor MeasureTheory
local notation "δ" => (d:𝓞 F)
open Gaussian Discrete Discrete.PartitionProfile
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
variable (z : J → Vec) (g₀ : LocalPerm)
local notation "common" => (fun _ : J => g₀)
local notation "left(" z "," ω "," t ")" => (Set.ofPred (fun j => t ≤ SiteLaw.score ω (z j)))
local notation "right(" z "," ω "," t ")" => (Set.ofPred (fun j => SiteLaw.score ω (z j) ≤ t))
local notation "principal" => (Ideal.span ({δ} : Set (𝓞 F)))
local notation "Alph" => (𝓞 F ⧸ principal)
local notation "modD" => (Ideal.Quotient.mk principal)
local notation "factors" => (Finsupp.support (divisor δ))
local notation "ex(" w ")" => (orderAt d w)
local notation "prime(" w ")" => (HeightOneSpectrum.asIdeal w ^ ex(w))
local notation "degF" => ((Module.finrank ℚ F) : ℝ)


open Branch
local notation "T" => (Unit ⊕ Unit)
local notation "row(" O ")" => (Matrix.of fun (_ : Unit) (_ : T) => (1:O))
local notation "w(" O ")" => (Matrix.of fun (_ : Unit) (_ : J) => (1:O))
local notation "bit" => ((2,0):Site)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)
local notation "Std(" ω ")" => (Finsupp.linearCombination ℝ ω std)
local notation "label(" u ")" => (pairOf (std,(0:ℝ)) ((0:Site →₀ ℝ),u))
local notation "sweep(" A "," d "," u ")" =>
  (arithmeticSweep A row(𝓞 F) d (fun _ => 1) label(u))

variable [Nonempty J] {ν : Measure (Site → ℝ)} [IsProbabilityMeasure ν] (l : FrameLaw A ν)
local notation "high(" f ")" => (Finset.sup' Finset.univ Finset.univ_nonempty f)
local notation "low(" f ")" => (Finset.inf' Finset.univ Finset.univ_nonempty f)
local notation "values(" ω "," z ")" => (fun j => SiteLaw.score ω (z j))

local notation "r(" A "," t ")" =>
  (dim (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A)
    (ofCoeffs std)) t))
variable (big : 1 < d)
local notation "small(" n ")" => (1 / ((n:ℝ)+1))
local notation "diff(" A "," t "," n ")" =>
  ((sweep(A,d,(t-small(n))) - sweep(A,d,t)) / small(n))
variable (B : AdelicModel F)

include big
theorem binary_derivative (t : ℝ) :
    Tendsto (fun n : ℕ => diff(A,t,n)) atTop (𝓝 (Real.log d * (2*r(A,t)-1))) := by
  obtain ⟨σ,_,_,h⟩ := Frame.frame_exists A
  have i (s : ℝ) : Integrable (fun ω : Site → ℝ => |Std(ω) - s|) (Frame.rescaled σ) := by
    simpa only [funext (binary_range s)] using integrable_range A d label(s) h big
  have e := (absolute_slope measurable_std i t).const_mul (Real.log d)
  rw [h std t,Measure.real_def,Measure.map_apply measurable_std measurableSet_Ici]
  refine e.congr fun n => ?_
  rw [binary_width A d h,binary_width A d h]
  ring

theorem binary_sweeps_iff :
    (∀ t : ℝ, sweep(A,d,t) = sweep(B,d,t)) ↔
      (∀ t : ℝ, r(A,t) = r(B,t)) := by
  refine ⟨fun eq t => ?_,fun eq t => ?_⟩
  · have a := binary_derivative A d big t
    simp_rw [eq] at a
    have u := tendsto_nhds_unique a (binary_derivative B d big t)
    have v := mul_left_cancel₀ (Real.log_pos (Nat.one_lt_cast.mpr big)).ne' u
    linarith
  obtain ⟨σ,_,_,h⟩ := Frame.frame_exists A
  have k := (Frame.binary_test A B h).mpr eq
  rw [binary_width A d h,binary_width B d k]

theorem all_common_iff :
    (∀ t : ℝ, sweep(A,d,t) = sweep(B,d,t)) ↔
    ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)), Function.Surjective p.mulVec →
      ∀ (e : ℕ+) (g : LocalPerm) (y : J → Vec),
        arithmeticSweep A p e (fun _ => g) y = arithmeticSweep B p e (fun _ => g) y := by
  constructor
  · intro h I J _ _ p hp e g y
    obtain ⟨σ,_,_,r⟩ := Frame.frame_exists A
    have k := (Frame.binary_test A B r).mpr ((binary_sweeps_iff A d big B).mp h)
    rw [frame_sweep A p e y g ℚ hp r,frame_sweep B p e y g ℚ hp k]
  exact fun h t => h _ sum_onto d 1 label(t)

end HeightGeometry.Tower
