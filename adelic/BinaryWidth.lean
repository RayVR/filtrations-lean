import ParityRange
import UniqueVariance

/-!
# A two-column measurement

The score of the first column uses a single normalized binary
site. The other column has a constant score.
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

theorem pair_range (u v : Vec) (ω : Site → ℝ) :
    scoreRange (pairOf u v) ω = |SiteLaw.score ω u - SiteLaw.score ω v| := by
  let f := values(ω,pairOf u v)
  have hi : high(f) = max (SiteLaw.score ω u) (SiteLaw.score ω v) := by
    apply le_antisymm ((Finset.sup'_le_iff _ _).mpr ?_) (max_le
      (Finset.le_sup' f (Finset.mem_univ (.inl ()))) (Finset.le_sup' f (Finset.mem_univ (.inr ()))))
    rintro (⟨⟩|⟨⟩) _
    · exact le_max_left _ _
    exact le_max_right _ _
  have lo : low(f) = min (SiteLaw.score ω u) (SiteLaw.score ω v) := by
    apply le_antisymm (le_min (Finset.inf'_le f (Finset.mem_univ (.inl ())))
      (Finset.inf'_le f (Finset.mem_univ (.inr ())))) ((Finset.le_inf'_iff _ _).mpr ?_)
    rintro (⟨⟩|⟨⟩) _
    · exact min_le_left _ _
    exact min_le_right _ _
  change high(f) - low(f) = _
  rw [hi,lo,max_sub_min_eq_abs,abs_sub_comm]

theorem binary_range (u : ℝ) (ω : Site → ℝ) :
    scoreRange label(u) ω = |Std(ω) - u| := by
  rw [pair_range]
  simp [SiteLaw.score]

include l in
theorem binary_width (u : ℝ) :
    sweep(A,d,u) = Real.log d * ∫ ω, |Std(ω) - u| ∂ν := by
  rw [parity_sweep A d label(u) 1 l]
  simp_rw [binary_range]

include l in
theorem integrable_range (big : 1 < d) :
    Integrable (scoreRange z) ν := by
  have h : Integrable (fun ω => ∫ t, stateCost w(𝓞 F) d z ω t) ν :=
    (state_average A w(𝓞 F) d z 1 ones_onto l).1.integral_prod_right
  simp_rw [parity_integral] at h
  have k : 0 < degF*Real.log d := mul_pos
    (Nat.cast_pos.mpr Module.finrank_pos) (Real.log_pos (Nat.one_lt_cast.mpr big))
  simpa only [mul_div_cancel_right₀ _ k.ne'] using h.div_const (degF*Real.log d)

theorem measurable_std : Measurable fun ω : Site → ℝ => Std(ω) := by
  simp only [Finsupp.linearCombination_single,smul_eq_mul]
  fun_prop

end HeightGeometry.Tower
