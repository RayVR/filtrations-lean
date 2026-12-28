import Mathlib

/-!
# A finite measure with an exponential moment

If two finite measures have exponential moments around zero,
equality of all ordinary moments suffices. The real power
series near zero extend to the same complex transform on
the common strip. This includes the imaginary axis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines

variable {F G : ℝ → ℝ → ℝ} {C D a b t : ℝ}


variable {μ ν : Measure ℝ}

theorem exponential_interior
    (bound : ∀ v : ℝ, |v| < 1/2 → Integrable (fun r => exp (v*r)) μ)
    (ht : |t| < 1/2) : t ∈ interior (integrableExpSet id μ) := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with v hv
  exact bound v hv

theorem mgf_near
    (h : ∀ v : ℝ, |v| < 1/2 → Integrable (fun r => exp (v*r)) μ)
    (k : ∀ v : ℝ, |v| < 1/2 → Integrable (fun r => exp (v*r)) ν)
    (eq : ∀ n : ℕ, (∫ r, r^n ∂μ) = ∫ r, r^n ∂ν) :
    mgf id μ =ᶠ[𝓝 0] mgf id ν := by
  have h₀ := hasFPowerSeriesAt_mgf (exponential_interior h (t := 0) (by norm_num))
  have k₀ := hasFPowerSeriesAt_mgf (exponential_interior k (t := 0) (by norm_num))
  simp only [id_eq,zero_mul,exp_zero,mul_one,eq] at h₀
  simp only [id_eq,zero_mul,exp_zero,mul_one] at k₀
  filter_upwards [h₀.eventually_hasSum_sub,k₀.eventually_hasSum_sub] with x a b
  exact a.unique b

theorem measure_moments [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v : ℝ, |v| < 1/2 → Integrable (fun r => exp (v*r)) μ)
    (k : ∀ v : ℝ, |v| < 1/2 → Integrable (fun r => exp (v*r)) ν)
    (eq : ∀ n : ℕ, (∫ r, r^n ∂μ) = ∫ r, r^n ∂ν) : μ = ν := by
  let S := {z : ℂ | |z.re| < 1/2}
  have con : Convex ℝ S := by
    have e : S = Complex.reCLM.toLinearMap ⁻¹' Ioo (-(1/2:ℝ)) (1/2) := by
      ext z
      change |z.re| < 1/2 ↔ -(1/2:ℝ) < z.re ∧ z.re < 1/2
      exact abs_lt
    rw [e]
    exact (convex_Ioo ..).linear_preimage _
  have hm : AnalyticOnNhd ℂ (complexMGF id μ) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => exponential_interior h hz)
  have kn : AnalyticOnNhd ℂ (complexMGF id ν) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => exponential_interior k hz)
  have lim : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa using Complex.continuous_ofReal.tendsto 0
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Complex.ofReal_ne_zero.mpr hr
  have freq : ∃ᶠ z in 𝓝[≠] (0:ℂ), complexMGF id μ z = complexMGF id ν z := by
    intro no
    have real := (mgf_near h k eq).filter_mono
      (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))
    obtain ⟨r,diff,same⟩ := ((lim.eventually no).and real).exists
    exact diff (by dsimp only; rw [complexMGF_ofReal,complexMGF_ofReal,same])
  have same := hm.eqOn_of_preconnected_of_frequently_eq kn con.isPreconnected
    (by norm_num [S] : (0:ℂ) ∈ S) freq
  apply Measure.ext_of_charFun
  funext r
  have val := same (show (r:ℂ)*Complex.I ∈ S by norm_num [S])
  simpa only [complexMGF_mul_I measurable_id.aemeasurable,Measure.map_id] using val

end HeightGeometry.Lines
