import NativeRanks

/-!
# A Gaussian tail can detect a larger variance

Restrict the standard normal to a unit interval. The lower bound
there suffices to detect any variance strictly above the limit.
-/

noncomputable section
open NumberField ValuedModule RankModule Filter Topology Set
  MeasureTheory ProbabilityTheory Discrete Discrete.PartitionProfile Gaussian
open scoped NNReal
namespace HeightGeometry.Scales
open Lines Mixture

variable {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  (q : ℝ≥0) (x z : ℝ)
local notation "γ" => (gaussianReal 0 q)
local notation "π(" ρ "," q ")" =>
  (Measure.prod (ρ : Measure ℝ≥0) (gaussianReal 0 q))
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "Q(" ξ ")" => (NNReal.mk (siteVariance ξ) siteVariance_nonneg)

local notation "η₁" => (gaussianReal 0 1)
local notation "m₀(" s ")" => (Measure.real π(ρ,1) (Set.ofPred (fun w => s ≤ sample w)))
local notation "scale₀" => ((Real.sqrt (2*Real.pi))⁻¹)

theorem interval_tail {u : ℝ} (hu : 0 ≤ u) :
    scale₀ * Real.exp (-(u+1)^2/2) ≤ (η₁).real (Ioc u (u+1)) := by
  let s := Ioc u (u+1)
  have m : MeasurableSet s := measurableSet_Ioc
  have eq : (η₁).real s = ∫ w in s, gaussianPDFReal 0 1 w := by
    rw [← integral_indicator_one m,integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_indicator m]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases w : z ∈ s <;> simp [w]
  have l (z : ℝ) (hz : z ∈ s) :
      scale₀ * Real.exp (-(u+1)^2/2) ≤ gaussianPDFReal 0 1 z := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have le := sq_le_sq' (by linarith [hz.1] : -(u+1) ≤ z) hz.2
    linarith
  have low := setIntegral_ge_of_const_le m (by unfold s; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    l (integrable_gaussianPDFReal 0 1).integrableOn
  rw [← eq,smul_eq_mul] at low
  simpa [s,Real.volume_real_Ioc] using low

theorem interval_product {a : ℝ≥0} {u : ℝ} (hu : 0 ≤ u) :
    (ρ : Measure ℝ≥0).real (Ici a) * (scale₀ * Real.exp (-(u+1)^2/2)) ≤
      m₀(Real.sqrt (a:ℝ)*u) := by
  have sub : Ici a ×ˢ Ioc u (u+1) ⊆ {p | Real.sqrt (a:ℝ)*u ≤ sample p} :=
    fun p hp => mul_le_mul (Real.sqrt_le_sqrt hp.1) hp.2.1.le hu (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left (interval_tail hu) measureReal_nonneg).trans ?_
  refine le_trans ?_ (measureReal_mono sub)
  rw [Measure.real_def,Measure.real_def,Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul]

theorem tail_contradiction {a k c m : ℝ} (ha : 1 < k*a) (hp : 0 < m)
    (h : ∀ u : ℝ, 0 < u → m * Real.exp (-(u+1)^2/2) ≤ Real.exp (c - k*a*u^2/2)) :
    False := by
  obtain ⟨u,p,q,r⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop (4/(k*a-1))).and
      (eventually_gt_atTop (c+1-Real.log m)))).exists
  have s := h u p
  conv_lhs at s => lhs; rw [← Real.exp_log hp]
  rw [← Real.exp_add,Real.exp_le_exp] at s
  have e := (div_lt_iff₀ (by linarith : 0 < k*a-1)).mp q
  linarith [mul_lt_mul_of_pos_right e p]

end HeightGeometry.Scales
