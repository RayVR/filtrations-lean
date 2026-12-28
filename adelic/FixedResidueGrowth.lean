import DigitLimit

/-!
# Arbitrarily slow convergence at a prescribed residue

Choose the finite place and the uniform low digit first.
Any prescribed sublinear function is eventually below the
contact with that same digit at every real depth. One
centered point suffices for the whole tail. Its height is
infinite. The point can be arbitrarily close to any centered
point of finite support orthogonal to the low digit.
The same sum with the low digit works for every threshold.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry EntropyCone Function LatticeBox DigitProfile
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)

theorem sublinear_contact (v : V) (z d : X) [IsCentered z] [IsCentered d] :
    Tendsto (fun t : ℝ≥0 => contact v z d t / (t:ℝ)) atTop (𝓝 0) := by
  have escape : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have recov := recover_closure (fun _ => v) (fun t : ℝ≥0 => t)
    (escape.const_mul_atTop v.normalizedLogNorm_pos)
    (centered_height_closure z) (centered_height_closure d)
  have lim := (recov.sub_const ⟪z,d⟫).const_mul v.normalizedLogNorm
  rw [sub_self,mul_zero] at lim
  refine lim.congr' ?_
  filter_upwards [escape.eventually (eventually_gt_atTop 0)] with t pos
  simp only [contact,CatZeroCone.inner_smul_right]
  field_simp

theorem fixed_residue_growth (v : V) {R : (SampleSpace → Unit → ZMod (v.p ^ 1))} (hr : Uniform R)
    {z : X} [IsCentered z] (hz : IsFinitelySupported z) (orth : ⟪info X R,z⟫ = 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ u : X, IsCentered u ∧ (HeightLE z 0 → HeightLE u 0) ∧ dist z u < ε ∧
      ∀ b : ℝ≥0 → ℝ, Tendsto (fun t : ℝ≥0 => b t / (t:ℝ)) atTop (𝓝 0) →
        ∃ w : X, IsCentered w ∧ ⟪info X R,w⟫ = 0 ∧ dist z w < ε ∧
          w ∔ info X R = u ∔ info X R ∧
          (∀ᶠ t : ℝ≥0 in atTop, b t < contact v w (info X R) t) ∧
          Tendsto (contact v w (info X R)) atTop atTop ∧
          Tendsto (fun t : ℝ≥0 => contact v w (info X R) t / (t:ℝ)) atTop (𝓝 0) ∧
          ∀ c, ¬ HeightLE w c := by
  have log : 0 < Real.log v.p := Real.log_pos (by exact_mod_cast v.prime_p.one_lt)
  obtain ⟨s₀,sp₀,close⟩ := exists_pos_mul_lt (half_pos pos) (Real.sqrt (Real.log v.p))
  let s := min s₀ 1
  have sp : 0 < s := lt_min sp₀ zero_lt_one
  have small : Real.sqrt (Real.log v.p) * s < ε/2 :=
    (mul_le_mul_of_nonneg_left (min_le_left ..) (Real.sqrt_nonneg _)).trans_lt close
  let r (i : ℕ) : ℝ≥0 := ⟨s * (1/2 : ℝ)^i,by positivity⟩
  have decay (i : ℕ) : (r i : ℝ) * Real.sqrt (Real.log v.p) ≤
      Real.sqrt (Real.log v.p) * s * (1 / 2 : ℝ)^i := by
    change s * (1/2 : ℝ)^i * _ ≤ _
    exact le_of_eq (by ring)
  have cap (i) : r i ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    change s * (1/2 : ℝ)^i ≤ 1
    exact (mul_le_of_le_one_right sp.le (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (min_le_right ..)
  obtain ⟨u,cu,free,du,many⟩ := period_limit v hr hz orth cap decay
  refine ⟨u,cu,free,by linarith only [du,small],?_⟩
  intro b slow
  let c (i : ℕ) := v.normalizedLogNorm * ((r i : ℝ) * Real.log v.p)
  have pc (i) : 0 < c i :=
    mul_pos v.normalizedLogNorm_pos (mul_pos (show 0 < s * (1/2 : ℝ)^i by positivity) log)
  have escape : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have root : Tendsto (fun t : ℝ≥0 => Real.sqrt (t:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp escape
  let h (t : ℝ≥0) := |b t| + Real.sqrt (t:ℝ)
  have sub : Tendsto (fun t : ℝ≥0 => h t / (t:ℝ)) atTop (𝓝 0) := by
    have lim := slow.abs.add root.inv_tendsto_atTop
    simpa only [h,add_div,Real.sqrt_div_self,abs_div,abs_of_nonneg (NNReal.coe_nonneg _),
      Pi.inv_apply,abs_zero,zero_add] using lim
  obtain ⟨A,pa,cover⟩ := cover_sublinear sub pc
  obtain ⟨w,cw,zero,near,eq,reach⟩ := many A pa
  have high : ∀ᶠ t : ℝ≥0 in atTop, h t < contact v w (info X R) t := by
    filter_upwards [cover] with t ht
    obtain ⟨i,le,gt⟩ := ht
    exact gt.trans_le (reach i t le)
  have big := tendsto_atTop_mono' atTop
    (high.mono fun t gt => (le_add_of_nonneg_left (abs_nonneg (b t))).trans gt.le) root
  refine ⟨w,cw,zero,by linarith only [near,small],eq,?_,big,
    sublinear_contact v w (info X R),?_⟩
  · exact high.mono fun t gt =>
      ((le_abs_self _).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans_lt gt
  intro a upper
  obtain ⟨t,gt⟩ := (big.eventually (eventually_gt_atTop a)).exists
  apply gt.not_ge
  simpa using contact_budget {v} (fun _ => t) upper (heightLE_info_zero R)

end JetGeometry
