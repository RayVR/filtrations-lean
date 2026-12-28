import Mathlib

/-!
# Positive additive prices as integrals

Monotonicity bounds an additive map on the unit ball.
Its real linear extension then admits a Riesz measure.
-/

noncomputable section
open MeasureTheory Topology Set

namespace HeightGeometry.Prices
variable {T : Type} [TopologicalSpace T] [CompactSpace T]

theorem continuous_price {φ : C(T,ℝ) →+ ℝ} (mono : Monotone φ) :
    Continuous φ := by
  apply φ.continuous_of_isBounded_nhds_zero (Metric.closedBall_mem_nhds 0 one_pos)
  refine (isCompact_Icc (a := φ (-1)) (b := φ 1)).isBounded.subset ?_
  rintro _ ⟨f,mem,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right] at mem
  have le (z : T) : -1 ≤ f z ∧ f z ≤ 1 :=
    abs_le.mp ((Real.norm_eq_abs _).symm.le.trans ((f.norm_coe_le_norm z).trans mem))
  exact ⟨mono (show -1 ≤ f from fun z => (le z).1),mono (show f ≤ 1 from fun z => (le z).2)⟩

theorem measure_price [T2Space T] [MeasurableSpace T] [BorelSpace T]
    {φ : C(T,ℝ) →+ ℝ} (mono : Monotone φ) :
    ∃ μ : Measure T, IsFiniteMeasure μ ∧ ∀ f : C(T,ℝ), (∫ z, f z ∂μ) = φ f := by
  let forget : CompactlySupportedContinuousMap T ℝ →ₗ[ℝ] C(T,ℝ) :=
    { toFun := fun f => f.toContinuousMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let l : CompactlySupportedContinuousMap T ℝ →ₚ[ℝ] ℝ :=
    ⟨(φ.toRealLinearMap (continuous_price mono)).toLinearMap.comp forget,
      fun _ _ h => mono h⟩
  refine ⟨RealRMK.rieszMeasure l,inferInstance,fun f => ?_⟩
  exact RealRMK.integral_rieszMeasure l ⟨f,HasCompactSupport.of_compactSpace f⟩

end HeightGeometry.Prices
