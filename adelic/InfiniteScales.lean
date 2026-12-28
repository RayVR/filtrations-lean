import StepHeight

/-!
# A variance law with a zero atom and infinitely many positive scales

Map n to the inverse of n, with zero mapped to zero.
Geometric weights with parameter one half give mass one half
to zero and one quarter to one. The remaining atoms are distinct.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House
namespace HeightGeometry.Scales
open Gaussian.ConvexLogVolume PlaceModule MetricLattice ValuedLattice

local notation "s(" n ")" => ((n:ℕ):ℝ≥0)⁻¹
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "P" => (ρ : Measure ℝ≥0)

theorem gap_at_one (h : 1/4 ≤ (P).real {1}) : Real.exp (-5) ≤ ∫ v, gap v ∂ρ := by
  have m : Integrable gap P := by simpa using gap_int ρ 1
  let f := Set.indicator ({1} : Set ℝ≥0) (fun _ => gap 1)
  have i : Integrable f P := (integrable_const _).indicator (measurableSet_singleton 1)
  have l : f ≤ gap := by
    intro v
    by_cases e : v = 1
    · subst v
      simp [f]
    simpa [f,e] using gap_nonneg v
  apply le_trans _ (integral_mono i m l)
  unfold f
  rw [integral_indicator_const _ (measurableSet_singleton 1),smul_eq_mul]
  exact le_trans (by linarith only [gap_one] : Real.exp (-5) ≤ 1/4 * gap 1)
    (mul_le_mul_of_nonneg_right h (gap_nonneg 1))

theorem infinite_scales :
    ∃ ν : ProbabilityMeasure ℝ≥0,
      (∀ᵐ v ∂(ν : Measure ℝ≥0), v ≤ 1) ∧
      Real.exp (-5) ≤ (∫ v, gap v ∂ν) ∧
      (ν : Measure ℝ≥0).real {0} = 1/2 ∧
      (∀ n : ℕ, 0 < (ν : Measure ℝ≥0).real {s(n)}) := by
  let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have hp : p ≠ 0 := fun h => by have x := congrArg Subtype.val h; norm_num [p] at x
  have lt : p ≠ 1 := fun h => by have x := congrArg Subtype.val h; norm_num [p] at x
  let a := fun n : ℕ => s(n)
  have m : Measurable a := measurable_of_countable _
  have j : Function.Injective a := fun _ _ h => Nat.cast_injective (inv_injective h)
  let ν : ProbabilityMeasure ℝ≥0 := ⟨(geometricMeasure p).map a,⟨by
    rw [Measure.map_apply m MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩⟩
  have e (n : ℕ) : (ν : Measure ℝ≥0).real {s(n)} = (geometricMeasure p).real {n} := by
    change ((geometricMeasure p).map a).real {a n} = _
    rw [Measure.real_def,Measure.map_apply m (measurableSet_singleton _),
      ← Set.image_singleton,j.preimage_image]
    rfl
  refine ⟨ν,?_,gap_at_one ν ?_,?_,fun n => (geometricMeasure_real_singleton_pos hp lt n).trans_eq (e n).symm⟩
  · change ∀ᵐ v ∂(geometricMeasure p).map a, v ≤ 1
    apply (ae_map_iff m.aemeasurable measurableSet_Iic).mpr
    apply Eventually.of_forall
    intro n
    change s(n) ≤ 1
    cases n with
    | zero => simp
    | succ k => exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos _))
  · have b := e 1
    rw [geometricMeasure_real_singleton hp] at b
    norm_num [p] at b
    exact b.ge
  have b := e 0
  rw [geometricMeasure_real_singleton hp] at b
  norm_num [p] at b
  exact b

end HeightGeometry.Scales
