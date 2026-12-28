import DominatedMass
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# A bounded density for a dominated mass

The density is measurable. Its bounds hold everywhere.
Every other density with the same set integrals agrees
almost everywhere.
-/

noncomputable section
open MeasureTheory Filter Set Topology Function
namespace HeightGeometry.Frame
variable {B : Type} [MeasurableSpace B] (ρ : Measure B) [IsFiniteMeasure ρ]
  (c : ℝ) (f : Set B → ℝ) (b : ∀ S, MeasurableSet S → 0 ≤ f S ∧ f S ≤ c * ρ.real S)
  (a : ∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T → f (S ∪ T) = f S + f T)

include a b

theorem mass_density (pos : 0 ≤ c) :
    ∃ w : B → ℝ, Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ c) ∧
      ∀ S, MeasurableSet S → (∫ x in S, w x ∂ρ) = f S := by
  obtain ⟨ν,h,e⟩ := dominated_mass ρ c f b a
  have ac : ν ≪ ρ := by
    apply Measure.AbsolutelyContinuous.mk
    intro S s z
    have eq : ν.real S = 0 := le_antisymm
      ((e S s).trans_le ((b S s).2.trans (by simp [Measure.real_def,z]))) measureReal_nonneg
    rw [← ofReal_measureReal (μ := ν),eq,ENNReal.ofReal_zero]
  let w (x : B) := (ν.rnDeriv ρ x).toReal
  have m : Measurable w := (ν.measurable_rnDeriv ρ).ennreal_toReal
  have k (S : Set B) : (∫ x in S, w x ∂ρ) = ν.real S := Measure.setIntegral_toReal_rnDeriv ac S
  have ub : ∀ᵐ x ∂ρ, w x ≤ c := by
    refine ae_le_of_forall_setIntegral_le (f := w) Measure.integrable_toReal_rnDeriv
      (integrable_const c) ?_
    intro S s _
    rw [k,e S s,setIntegral_const,smul_eq_mul,mul_comm]
    exact (b S s).2
  refine ⟨fun x => min (w x) c,m.min measurable_const,fun x =>
    ⟨le_min ENNReal.toReal_nonneg pos,min_le_right _ _⟩,fun S s => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) ((k S).trans (e S s))
  filter_upwards [ae_restrict_of_ae ub] with x a
  exact min_eq_left a

end HeightGeometry.Frame
