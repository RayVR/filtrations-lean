import ParityStates

/-!
# Parity sweeps measure mean width in the frame law

Only the interval between the smallest and largest scores
contributes. Dimensions use natural logarithms.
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

omit [NumberField F] in
theorem ones_onto : Function.Surjective (w(𝓞 F)).mulVec := by
  classical
  let j := Classical.arbitrary J
  intro y
  refine ⟨Pi.single j (y ()),?_⟩
  ext i
  simp [Matrix.mulVec,dotProduct,Pi.single_apply]

def scoreRange (ω : Site → ℝ) := high(values(ω,z)) - low(values(ω,z))

theorem range_nonneg (ω : Site → ℝ) : 0 ≤ scoreRange z ω := by
  let j := Classical.arbitrary J
  have mem := Finset.mem_univ j
  exact sub_nonneg.mpr ((Finset.inf'_le _ mem).trans (Finset.le_sup' values(ω,z) mem))

theorem parity_integral (ω : Site → ℝ) :
    (∫ t, stateCost w(𝓞 F) d z ω t) = scoreRange z ω * (degF*Real.log d) := by
  let f (j : J) := SiteLaw.score ω (z j)
  have e : stateCost w(𝓞 F) d z ω =
      (Icc low(f) high(f)).indicator (fun _ => degF*Real.log d) := by
    funext t
    rw [stateCost,parity_state]
    have c : (left(z,ω,t)).Nonempty ∧ (right(z,ω,t)).Nonempty ↔
        t ∈ Icc low(f) high(f) := by
      simp [Set.Nonempty,Finset.le_sup'_iff,Finset.inf'_le_iff,f,and_comm]
    by_cases h : t ∈ Icc low(f) high(f)
    · rw [ite_eq_left (c.mpr h),indicator_of_mem h]
    rw [ite_eq_right (mt c.mp h),indicator_of_notMem h]
  rw [e,integral_indicator_const _ measurableSet_Icc,smul_eq_mul,Real.volume_real_Icc,
    max_eq_left (show 0 ≤ high(f)-low(f) from range_nonneg z ω)]
  rfl

include l in
theorem parity_sweep :
    arithmeticSweep A w(𝓞 F) d common z = Real.log d * ∫ ω, scoreRange z ω ∂ν := by
  have h := (state_average A w(𝓞 F) d z g₀ ones_onto l).2
  simp_rw [parity_integral] at h
  rw [integral_mul_const] at h
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne' :
    degF ≠ 0)
  rw [← h]
  ring

end HeightGeometry.Tower
