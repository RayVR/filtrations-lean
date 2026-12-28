import FibreCollision
import PairPencil

/-!
# Full norm does not imply good reduction

Fix any two distinct algebraic integers s, t. Take independent
uniform base-q digits V and U. The interpolant (t-T)V+(T-s)U
has full norm for one period. At any prime that identifies s
and t, its curve loses at least (log q)/2 of its degree.
The residue characteristic need not equal q.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (A : FiltrationCone F)
  {s t : 𝓞 F} {q : ℕ}

local notation "θ" => window 1 1 (q : ℝ)
local notation "a" => (fun _ : Unit => θ)
local notation "α" => (Unit → ZMod (q^1))

/-- The degree uses the length of the interval in the spectral parameter. -/
theorem first_weight {l r : ℝ} (lo : 0 < l) (le : l ≤ r) :
    lebesgueWeight (window 1 l r) = r-l := by
  have data (μ : ℝ) : (∑' j, (window 1 l r j μ : ℝ)) =
      (Set.Ioc l r).indicator (fun _ => (1 : ℝ)) μ := by
    rw [tsum_eq_single 0 (fun j hj => by simp [window_apply,hj])]
    by_cases mem : μ ∈ Set.Ioc l r <;> simp [window_apply,mem,-Set.mem_Ioc]
  unfold lebesgueWeight
  simp_rw [data]
  have sub : Set.Ioc l r ⊆ Set.Ioi 0 := fun _ h => lo.trans h.1
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right sub]
  simp [Measure.real,Real.volume_Ioc,sub_nonneg.mpr le]

/-- A single window is the one-digit extension of the zero
profile, with entropy log q. -/
theorem first_window (prime : q.Prime) : IsOneDigitExtension q 0 1 a 0 where
  left _ := by simpa using isPeriodSum_period prime zero_lt_one 1
  right _ := by
    have z : window 0 1 (q * (1:ℝ)) = 0 := by ext; simp [window_apply]
    simpa only [z,Pi.zero_apply] using isPeriodSum_period prime zero_lt_one 0
  lo_pos := zero_lt_one
  interlaced _ := ⟨zero_le,fun j μ => by simp [window_apply]⟩
  gap _ j μ diff := by
    by_contra off
    apply diff
    simp [window_apply,show μ ∉ Set.Ioc 1 (q : ℝ) from by simpa using off,-Set.mem_Ioc]

/-- For the one-digit pencil the integral of the gaps is q−1. -/
theorem first_degree (prime : q.Prime) :
    (linearPolynomialCoords Unit).orbitDegreeBound (Sum.elim a 0) = (q : ℝ) - 1 := by
  have gt : 1 < (q : ℝ) := by exact_mod_cast prime.one_lt
  simp [PolynomialCoords.orbitDegreeBound,Fintype.sum_sum_type,first_weight one_pos gt.le,
    show lebesgueWeight 0 = 0 from by simp [lebesgueWeight]]

/-- Over every number field and for every pair of distinct
integral centres, one pencil has bad reduction at every prime
that identifies the two centres. Its degree before reduction
is independent of the choice of centres. -/
theorem bad_pencil (prime : q.Prime) (ne : s ≠ t) :
    ∃ (W : SampleSpace → Unit ⊕ Unit → 𝓞 F) (Ω : LimitBundleFiltration A),
      A.HasFullNorm (fun _ => θ) W ∧ IsJetCurve a 0 W Ω ∧
      Ω.degree = (q : ℝ) - 1 ∧
      ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.toResidue s = 𝔭.toResidue t →
        Real.log q / 2 ≤ Ω.degree - (𝔭.redBundleFiltration Ω).degree := by
  let : Fact q.Prime := ⟨prime⟩
  obtain ⟨E,D,joint⟩ := exists_uniform_pair α α
  let V (o : SampleSpace) (k : Unit) : 𝓞 F := (E o k).val
  let U (o : SampleSpace) (k : Unit) : 𝓞 F := (D o k).val
  have period : IsPeriodSum q 1 θ := by simpa using isPeriodSum_period prime zero_lt_one 1
  have together : A.HasFullNorm (fun _ => θ) (concat V U) := by
    have uniform := joint.comp_equiv (Equiv.sumArrowEquivProdArrow Unit Unit (ZMod (q^1))).symm
    have eq : (fun o k => (((Equiv.sumArrowEquivProdArrow Unit Unit (ZMod (q^1))).symm
        (pair E D o) k).val : 𝓞 F)) = concat V U := by
      ext o (k|k) <;> rfl
    rw [← eq]
    exact period.hasFullNorm_val uniform
  have full := interpolant_full ne together
  have support (k : Unit) : (a k).IsSupportedIn θ := fun _ _ nz => period.eq_one nz
  have step := first_window prime
  obtain ⟨unique,degree⟩ := pencil full support step.interlaced
  obtain ⟨Ω,h⟩ := unique.exists
  have deg := (degree Ω h).1
  refine ⟨_,Ω,full,h,?_,?_⟩
  · exact deg.trans (first_degree prime)
  have fv : A.HasFullNorm a V := period.hasFullNorm_val joint.fst
  have fu : A.HasFullNorm a U := period.hasFullNorm_val joint.snd
  obtain ⟨left,right⟩ := interpolant_fibres ne fv.dependsOnFinite fu.dependsOnFinite h
  rw [fv.digitPoint_eq_info_of_isPeriodSum (e := fun _ => 1) (fun _ => period)
    joint.fst (.comp_left .rfl (fun (y : α) k => ((y k).val : 𝓞 F)))] at left
  rw [fu.digitPoint_eq_info_of_isPeriodSum (e := fun _ => 1) (fun _ => period)
    joint.snd (.comp_left .rfl (fun (y : α) k => ((y k).val : 𝓞 F)))] at right
  have small : (linearPolynomialCoords Unit).HasSmallGaps (Sum.elim a 0) := by
    simpa using step.hasSmallGaps
  have sq : ‖Ω‖^2 = Real.log q := by
    rw [← Ω.norm_fibre (s : F),left,joint.fst.norm_info_sq]
    simp
  intro 𝔭 congr
  have bound := independent_collision 𝔭 h deg small congr joint
    (congrArg 𝔭.red left) (congrArg 𝔭.red right)
  have z : profileMass (0 : Unit → DigitProfile) = 0 := by
    simp [profileMass,logMass,logInner]
  have m : profileMass a = Real.log q := by simp [profileMass,period.logMass_eq]
  rw [sq,z,m] at bound
  linarith

end JetGeometry
