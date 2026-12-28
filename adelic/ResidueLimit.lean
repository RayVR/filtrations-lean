import GeneratedHeight

/-!
# The limit of one sequence of residue values

Increasing the Lipschitz constant can raise the height. For
each fixed finite expression that increase is bounded. These
expressions suffice at price zero, so the reciprocal price
recovers the unpriced value at every residue target.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
  Finset ParabolicBundle ModP Discrete EntropyCone DigitProfile RealFiltration
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

variable (τ : X.LimitFiltrationModP)
local notation "p₀" => cheapestLift 0 0 τ
local notation "q(" n ")" => cheapestLift n (n:ℝ≥0)⁻¹ τ
local notation "V₀" => liftValue 0 0 τ

theorem residue_tendsto : Tendsto (residueValue τ) atTop (𝓝 V₀) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have low : ¬ ‖p₀‖^2 ≤ a := by rw [← lift_value_eq]; exact not_le.mpr ha
    rw [norm_lift_iff] at low
    push Not at low
    obtain ⟨x,hx,t,_,large⟩ := low
    simp only [liftScore,NNReal.coe_zero,zero_mul,sub_zero] at large
    obtain ⟨b,cheap⟩ := hx.finite_height
    have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have small : Tendsto (fun n : ℕ => 2*(n:ℝ)⁻¹*b) atTop (𝓝 0) := by
      simpa using (inv.const_mul 2).mul_const b
    filter_upwards [small.eventually_lt_const (sub_pos.mpr large)] with n hn
    have h := cheap n
    rw [mul_zero,add_zero] at h
    have le := lift_minimum n (n:ℝ≥0)⁻¹ τ hx.centered
    have same := X.isConeEmbedding_reduce.map_inner x x
    rw [CatZeroCone.inner_self,CatZeroCone.inner_self] at same
    rw [dist_sq_eq τ,same,NNReal.coe_inv,NNReal.coe_natCast] at le
    unfold residueValue
    linarith only [hn,(le_add_of_nonneg_right (sq_nonneg _)).trans le,
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  intro a ha
  exact Eventually.of_forall (fun n => (lift_bound τ n).trans_lt ha)

theorem residue_near (n : ℕ) :
    dist p₀ q(n)^2 + 2*(n:ℝ)⁻¹*lipschitzHeight n q(n) ≤ V₀ - residueValue τ n := by
  have le := lift_secant n 0 τ (n:ℝ≥0)⁻¹
  rw [NNReal.coe_zero,sub_zero,NNReal.coe_inv,NNReal.coe_natCast,lift_unpriced n τ 0,
    lift_zero n τ 0] at le
  exact le

theorem residue_lift_tendsto : Tendsto (fun n : ℕ => q(n)) atTop (𝓝 p₀) := by
  have gap : Tendsto (fun n : ℕ => V₀ - residueValue τ n) atTop (𝓝 0) := by
    simpa using (residue_tendsto τ).const_sub V₀
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [gap.eventually_lt_const (sq_pos_of_pos pos)] with n hn
  rw [dist_comm]
  have le : dist p₀ q(n)^2 ≤ V₀ - residueValue τ n :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) lipschitzHeight_nonneg)).trans
      (residue_near τ n)
  exact lt_of_pow_lt_pow_left₀ 2 pos.le (le.trans_lt hn)

theorem full_norm_limit {κ : Type} [Fintype κ] {a : κ → DigitProfile}
    {W : SampleSpace → κ → 𝓞 F} (compact : IsCompactlySupported a) (fin : DependsOnFinite W) :
    X.HasFullNorm a W ↔
      Tendsto (residueValue (X.limitDigitFiltration a W)) atTop (𝓝 (profileInner a a)) := by
  rw [full_norm_iff 0 compact fin]
  exact ⟨fun eq => eq ▸ residue_tendsto _,tendsto_nhds_unique (residue_tendsto _)⟩

end HeightGeometry
