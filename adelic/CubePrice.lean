import CubeRange

/-!
# Parity measures an expected maximum

The bound on the absolute error is uniform in the threshold.
The number of columns in this particular test is 2^n + 2.
-/

noncomputable section
open NumberField MeasureTheory ProbabilityTheory Discrete Gaussian Filter Topology
open scoped NNReal
namespace HeightGeometry.Cuts
open Tower
local notation "Sites" => (Site → ℝ)
local notation "law₀" => SiteLaw.law
local notation "bit(" i ")" => ((2,(i:ℕ)) : Site)
local notation "q₀" => (SiteLaw.weight bit(0))
local notation "γ₀" => (gaussianReal 0 q₀)
local notation "m₀" => (∫ z : ℝ, |z| ∂γ₀)
local notation "X(" i ")" => (fun ω : Sites => |ω bit(i)|)
local notation "a₀(" n "," ω ")" => ((n:ℝ)⁻¹ * ∑ i : Fin n, |ω bit(Fin.val i)|)
local notation "a₁(" n ")" => (fun ω : Sites => a₀(n,ω))
local notation "err(" n ")" => (Real.sqrt (((q₀:ℝ)-m₀^2)/(n:ℝ)))

local notation "W" => ((Site →₀ ℝ) × ℝ)
local notation "cells(" n ")" => (Bool ⊕ (Fin n → Bool))
local notation "sign₀(" b ")" => (cond b (1:ℝ) (-1))
variable (n : ℕ) (t : ℝ)

variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (ρ : ProbabilityMeasure ℝ≥0) (law : FrameLaw A (Frame.rescaled ρ))
local notation "μ" => (ρ : Measure ℝ≥0)
local notation "samples" => (ℝ≥0 × Sites)
local notation "P" => (Measure.prod μ law₀)
local notation "s(" v ")" => (Real.sqrt ((v:ℝ≥0):ℝ))
local notation "r" => (∫ v : ℝ≥0, s(v) ∂ρ)
local notation "M₀(" ρ "," t ")" =>
  (∫ v : ℝ≥0, max t s(v) ∂(ρ : ProbabilityMeasure ℝ≥0))
local notation "row(" J ")" => (Matrix.of fun (_ : Unit) (_ : J) => (1:𝓞 F))
local notation "parity(" A "," n "," t ")" =>
  (arithmeticSweep A row(cells(n)) 2 (fun _ => 1) (cubeScores n t))
local notation "cost(" n "," t "," x ")" =>
  (max (m₀*t) (s((Prod.fst (x:samples))) * a₀(n,(Prod.snd (x:samples)))))
local notation "unit₀" => (2*Real.log 2)
local notation "unit₁" => (2*Real.log 2 * m₀)

variable (ht : 0 ≤ t) (hn : 0 < n)

include ht law in
theorem cube_price : parity(A,n,t) = unit₀ * ∫ x : samples, cost(n,t,x) ∂P := by
  have i : Integrable (scoreRange (cubeScores n t)) ((P).map Frame.rescale) :=
    integrable_range A 2 _ law (by decide)
  have e (x : samples) : scoreRange (cubeScores n t) (Frame.rescale x) = 2*cost(n,t,x) := by
    rw [cube_range _ _ ht]
    simp only [Frame.rescale,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),← Finset.mul_sum]
    rw [mul_left_comm (n:ℝ)⁻¹]
  rw [parity_sweep A 2 _ _ law]
  change Real.log ((2:ℕ+):ℝ) * (∫ ω, scoreRange (cubeScores n t) ω ∂(P).map Frame.rescale) = _
  rw [integral_map Frame.rescale_measurable.aemeasurable i.aestronglyMeasurable]
  simp_rw [e]
  rw [integral_const_mul]
  norm_num
  ring

include hn law ht in
theorem cube_bound :
    |parity(A,n,t) - unit₁*M₀(ρ,t)| ≤ unit₀ * err(n) := by
  obtain ⟨σ,i,_,f⟩ := Frame.frame_exists A
  obtain rfl := Frame.variance_unique A law f
  have j := root_integrable i
  have k : Integrable a₁(n) law₀ := (cube_mean n hn).1.integrable (by norm_num)
  have a : Integrable (fun x : samples => cost(n,t,x)) P :=
    (integrable_const _).sup (j.mul_prod k)
  let shift := fun v : ℝ≥0 => m₀ * max t s(v)
  have b : Integrable shift μ := ((integrable_const t).sup j).const_mul _
  have u : (∫ x : samples, shift x.1 ∂P) = m₀*M₀(ρ,t) := by
    rw [integral_fun_fst shift,probReal_univ,one_smul]
    exact integral_const_mul _ _
  have l := j.mul_prod (k.sub (integrable_const m₀)).abs
  have pos : 0 < unit₀ := mul_pos zero_lt_two (Real.log_pos (by norm_num))
  rw [cube_price n t A ρ law ht,mul_assoc unit₀,← u,← mul_sub,abs_mul,abs_of_pos pos]
  apply mul_le_mul_of_nonneg_left _ pos.le
  rw [← integral_sub a (b.comp_fst law₀),← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le l ?_)
  · change (∫ x : samples, s((x.1)) * |a₀(n,(x.2))-m₀| ∂P) ≤ _
    rw [integral_prod_mul (fun v : ℝ≥0 => s(v)) (fun ω : Sites => |a₀(n,ω)-m₀|)]
    exact (mul_le_of_le_one_left (integral_nonneg fun ω => abs_nonneg _) (mean_scale A ρ law).2.1).trans
      (cube_error n hn)
  apply Eventually.of_forall
  intro x
  change ‖cost(n,t,x) - m₀ * max t s((x.1))‖ ≤ s((x.1)) * |a₀(n,(x.2))-m₀|
  rw [Real.norm_eq_abs,mul_max_of_nonneg _ _ binary_abs.2.le,
    max_comm (m₀*t),max_comm (m₀*t),mul_comm m₀ s((x.1))]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]

include ht law in
theorem cube_limit :
    Tendsto (fun k => parity(A,k,t)) atTop (𝓝 (unit₁*M₀(ρ,t))) := by
  have l : Tendsto (fun k : ℕ => err(k)) atTop (𝓝 0) := by
    have z := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    simpa only [div_eq_mul_inv,mul_zero,Real.sqrt_zero] using!
      (z.const_mul ((q₀:ℝ)-m₀^2)).sqrt
  have e := l.const_mul unit₀
  rw [mul_zero] at e
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun k =>
    dist_nonneg) ?_ e)
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.dist_eq]
  exact cube_bound k t A ρ law ht hk

end HeightGeometry.Cuts
