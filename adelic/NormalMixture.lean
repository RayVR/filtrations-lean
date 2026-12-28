import DyadicLimit

/-!
# A normal variance mixture from dyadic stability

The law of Y is the law of the product of the square root of V
and an independent standard normal. The law of V has first
moment equal to the second moment of Y. It can charge zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
  {u v : ℝ}


/-- An independent standard normal with a random change of scale. -/
def sample (p : ℝ≥0 × ℝ) : ℝ := √(p.1:ℝ) * p.2

theorem sample_measurable : Measurable sample := by
  unfold sample
  fun_prop

/-- The joint law of the variance and an independent standard normal. -/
def joint (ρ : ProbabilityMeasure ℝ≥0) : Measure (ℝ≥0 × ℝ) :=
  (ρ : Measure ℝ≥0).prod (gaussianReal 0 1)

instance joint_probability (ρ : ProbabilityMeasure ℝ≥0) : IsProbabilityMeasure (joint ρ) := by
  unfold joint
  infer_instance

omit [IsProbabilityMeasure P] in
theorem char_map (hy : Measurable Y) (t : ℝ) :
    charFun (P.map Y) t = ∫ ω, phase (t * Y ω) ∂P := by
  rw [charFun_apply_real,integral_map hy.aemeasurable (by fun_prop)]
  simp only [phase,Complex.ofReal_mul]

theorem char_normal (t : ℝ) (v : ℝ≥0) :
    (∫ z, phase (t * sample (v,z)) ∂gaussianReal 0 1) = (factor t v:ℂ) := by
  have eq : (gaussianReal 0 1).map (fun z => sample (v,z)) = gaussianReal 0 v := by
    change (gaussianReal 0 1).map (fun z : ℝ => √(v:ℝ) * z) = _
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  rw [← char_map (by unfold sample; fun_prop),eq,charFun_gaussianReal,factor,
    Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem char_joint (ρ : ProbabilityMeasure ℝ≥0) (t : ℝ) :
    charFun ((joint ρ).map sample) t = ((∫ v, factor t v ∂ρ : ℝ) : ℂ) := by
  rw [char_map sample_measurable,joint,integral_prod _
    (phase_integrable (sample_measurable.const_mul t).aemeasurable)]
  simp_rw [char_normal]
  exact integral_ofReal (𝕜 := ℂ) (f := factor t)

theorem inner_square (v : ℝ≥0) :
    (∫ z, sample (v,z)^2 ∂gaussianReal 0 1) = (v:ℝ) := by
  have var := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun z => z) (by fun_prop),integral_id_gaussianReal] at var
  simp only [sub_zero,NNReal.coe_one] at var
  simp only [sample,mul_pow,Real.sq_sqrt v.coe_nonneg,integral_const_mul,var,mul_one]

omit [IsProbabilityMeasure P] in
theorem second (ρ : ProbabilityMeasure ℝ≥0)
    (d : IdentDistrib Y sample P (joint ρ)) (hs : Integrable (fun ω => Y ω ^ 2) P) :
    Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ ∧
      (∫ v : ℝ≥0, (v:ℝ) ∂ρ) = ∫ ω, Y ω ^ 2 ∂P := by
  have hj := d.sq.integrable_iff.mp hs
  unfold joint at hj
  constructor
  · simpa only [inner_square] using hj.integral_prod_left
  rw [d.sq.integral_eq,joint,integral_prod _ hj]
  simp only [inner_square]

/-- The mixing law is common to all frequencies and all thresholds. -/
theorem Dyadic.mixture (h : Dyadic P X Y) (hx : ∀ i, Measurable (X i))
    (hy : Measurable Y) (hi : Integrable Y P) (hs : Integrable (fun ω => Y ω ^ 2) P) :
    ∃ ρ : ProbabilityMeasure ℝ≥0, IdentDistrib Y sample P (joint ρ) ∧
      Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ ∧
      (∫ v : ℝ≥0, (v:ℝ) ∂ρ) = ∫ ω, Y ω ^ 2 ∂P := by
  obtain ⟨ρ,eq⟩ := h.characteristic hx hy hi hs
  have d : IdentDistrib Y sample P (joint ρ) := by
    refine ⟨hy.aemeasurable,sample_measurable.aemeasurable,Measure.ext_of_charFun ?_⟩
    funext t
    rw [char_map hy,char_joint,eq t]
  exact ⟨ρ,d,second ρ d hs⟩

end HeightGeometry.Mixture
