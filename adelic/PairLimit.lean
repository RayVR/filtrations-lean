import NormalOverlap

/-!
# A first variation for a pair of log-normal weights

A quadratic term in the exponent has no effect on the
first variation. This holds even at ties between weights.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines
variable (q : ℝ≥0) (u v : ℝ)
local notation "γ" => gaussianReal 0 q


/-- The expected maximum of a shifted normal and a constant. -/
def normalMax : ℝ := ∫ z, max (u+z) v ∂γ

theorem max_exp_integrable (r : ℝ) :
    Integrable (fun z => exp (r * max (u+z) v)) γ := by
  have h : Integrable (fun z => exp (r*u+r*z)+exp (r*v)) γ :=
    (normal_exp_int q (r*u) r).add (integrable_const _)
  refine h.mono' (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  rcases le_total (u+z) v with le|le
  · rw [max_eq_right le]
    exact le_add_of_nonneg_left (exp_pos _).le
  rw [max_eq_left le,mul_add]
  exact le_add_of_nonneg_right (exp_pos _).le

theorem mgf_first (c : ℝ) :
    Tendsto (fun r : ℝ => (exp (c*r^2)*mgf (fun z => max (u+z) v) γ r-1)/r)
      (𝓝[>] 0) (𝓝 (normalMax q u v)) := by
  let Y (z : ℝ) := max (u+z) v
  have hi : 0 ∈ interior (integrableExpSet Y γ) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset univ_mem fun r _ => max_exp_integrable q u v r)
  have dy : HasDerivAt (mgf Y γ) (normalMax q u v) 0 := by
    simpa only [zero_mul,exp_zero,mul_one] using! hasDerivAt_mgf hi
  have dc : HasDerivAt (fun r : ℝ => exp (c*r^2)) 0 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul c).exp
  have der := dc.mul dy
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero,one_mul,zero_add] at der
  have lim := der.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  simpa only [Y,Pi.mul_apply,zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero,one_mul,mgf_zero,
    smul_eq_mul,← div_eq_inv_mul] using! lim

/-- The rank with independent quadratic corrections in the two exponents. -/
def tiltedPair (A B r : ℝ) : ℝ :=
  ∫ z, max (exp (r*u+r^2*A+r*z)) (exp (r*v+r^2*B)) ∂γ

theorem tilt_int (A B r : ℝ) :
    Integrable (fun z => max (exp (r*u+r^2*A+r*z)) (exp (r*v+r^2*B))) γ :=
  (normal_exp_int q _ _).sup (integrable_const _)

theorem at_common (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    tiltedPair q u v c c r = exp (c*r^2)*mgf (fun z => max (u+z) v) γ r := by
  rw [tiltedPair,mgf,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← exp_add,mul_max_of_nonneg _ _ hr,add_max,Real.exp_strictMono.monotone.map_max,
    show c*r^2+r*(u+z)=r*u+r^2*c+r*z by ring,show c*r^2+r*v=r*v+r^2*c by ring]

theorem tilt_mono {A B D E : ℝ} (h : A ≤ D) (k : B ≤ E) (r : ℝ) :
    tiltedPair q u v A B r ≤ tiltedPair q u v D E r := by
  refine integral_mono (tilt_int q u v A B r) (tilt_int q u v D E r) (fun z => ?_)
  gcongr

theorem tilt_limit (A B : ℝ) :
    Tendsto (fun r : ℝ => (tiltedPair q u v A B r-1)/r)
      (𝓝[>] 0) (𝓝 (normalMax q u v)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (mgf_first q u v (min A B))
    (mgf_first q u v (max A B))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hn : 0 ≤ r := le_of_lt hr
    rw [← at_common q u v _ hn]
    exact div_le_div_of_nonneg_right
      (sub_le_sub (tilt_mono q u v (min_le_left _ _) (min_le_right _ _) r) le_rfl) hn
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hn : 0 ≤ r := le_of_lt hr
  rw [← at_common q u v _ hn]
  exact div_le_div_of_nonneg_right
    (sub_le_sub (tilt_mono q u v (le_max_left _ _) (le_max_right _ _) r) le_rfl) hn

end HeightGeometry.Lines
