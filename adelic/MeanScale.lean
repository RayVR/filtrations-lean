import PureFrame

/-!
# The mean scale and the Gaussian equality case

The error in the mean scale is half the mean squared
distance of the scale from one. This formula includes atoms
at zero and requires no choice of frame.
-/

noncomputable section
open NumberField MeasureTheory ProbabilityTheory Filter
open scoped NNReal
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (ρ : ProbabilityMeasure ℝ≥0) (law : FrameLaw A (Frame.rescaled ρ))
local notation "R" => (ρ : Measure ℝ≥0)
local notation "s" => (fun v : ℝ≥0 => Real.sqrt (v:ℝ))
local notation "r" => (∫ v : ℝ≥0, Real.sqrt (v:ℝ) ∂ρ)

theorem root_integrable {ρ : ProbabilityMeasure ℝ≥0}
    (i : Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ) :
    Integrable (fun v : ℝ≥0 => Real.sqrt (v:ℝ)) ρ := by
  refine (i.add (integrable_const 1)).mono_nonneg (by fun_prop)
    (.of_forall fun _ => Real.sqrt_nonneg _) (.of_forall fun v => ?_)
  change Real.sqrt (v:ℝ) ≤ (v:ℝ) + 1
  nlinarith [Real.sq_sqrt v.coe_nonneg,sq_nonneg (Real.sqrt (v:ℝ)-1)]

include law in
theorem mean_scale :
    0 < r ∧ r ≤ 1 ∧
    (∫ v : ℝ≥0, (Real.sqrt (v:ℝ) - 1)^2 ∂ρ) = 2*(1-r) ∧
    (r = 1 ↔ FrameLaw A SiteLaw.law) := by
  obtain ⟨σ,i,m,h⟩ := Frame.frame_exists A
  obtain rfl := Frame.variance_unique A law h
  have l : Integrable s R := root_integrable i
  have pos : 0 < r := by
    have nn : 0 ≤ s := fun _ => Real.sqrt_nonneg _
    refine lt_of_le_of_ne (integral_nonneg nn) fun z => ?_
    have e := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall nn) l).mp z.symm
    have a : (fun v : ℝ≥0 => (v:ℝ)) =ᵐ[R] 0 := by
      filter_upwards [e] with v hv
      change Real.sqrt (v:ℝ) = 0 at hv
      exact (Real.sq_sqrt v.coe_nonneg).symm.trans (by rw [hv,zero_pow (by decide)]; rfl)
    simp only [integral_congr_ae a,Pi.zero_apply,integral_zero] at m
    exact zero_ne_one m
  let f := fun v : ℝ≥0 => (Real.sqrt (v:ℝ)-1)^2
  have e : f = fun v : ℝ≥0 => (v:ℝ) - 2 * Real.sqrt (v:ℝ) + 1 := by
    funext v
    unfold f
    rw [sub_sq,Real.sq_sqrt v.coe_nonneg]
    ring
  have j : Integrable f R := by
    rw [e]
    exact (i.sub (l.const_mul 2)).add (integrable_const _)
  have k : (∫ v, f v ∂ρ) = 2*(1-r) := by
    have t : Integrable (fun v : ℝ≥0 => (v:ℝ) - 2 * Real.sqrt (v:ℝ)) R := i.sub (l.const_mul 2)
    simp only [e]
    rw [integral_add t (integrable_const _),
      integral_sub i (l.const_mul 2),integral_const_mul,m,integral_const,probReal_univ,one_smul]
    ring
  have nn : 0 ≤ f := fun _ => sq_nonneg _
  refine ⟨pos,by linarith only [integral_nonneg (μ := R) nn,k],k,?_,?_⟩
  · intro eq
    have z := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall nn) j).mp (k.trans (by rw [eq]; ring))
    have fix : id =ᵐ[R] fun _ => (1:ℝ≥0) := by
      filter_upwards [z] with v hv
      have w : Real.sqrt (v:ℝ) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hv)
      exact NNReal.eq ((Real.sq_sqrt v.coe_nonneg).symm.trans (by rw [w,one_pow,NNReal.coe_one]))
    have eq : R = Measure.dirac 1 := by
      simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul] using Measure.map_congr fix
    rwa [Frame.rescaled_normal _ eq] at law
  intro base
  let δ : ProbabilityMeasure ℝ≥0 := ⟨Measure.dirac 1,inferInstance⟩
  have ok : FrameLaw A (Frame.rescaled δ) := by
    rwa [Frame.rescaled_normal δ rfl]
  have eq := Frame.variance_unique A law ok
  rw [eq]
  simp [δ]

end HeightGeometry.Tower
