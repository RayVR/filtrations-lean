import IntervalTail

/-!
# A Gaussian mixture with a fixed tail exponent has bounded variance

An arbitrary constant in front of the exponential has no effect.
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

theorem tail_null {a b : ℝ≥0} {c : ℝ} (hb : 0 < (b:ℝ)) (lt : b < a)
    (h : ∀ s : ℝ, 0 < s → m₀(s) ≤ Real.exp (c - s^2 / (2*(b:ℝ)))) :
    (ρ : Measure ℝ≥0) (Ici a) = 0 := by
  rw [← measureReal_eq_zero_iff]
  by_contra ne
  have ha : 0 < (a:ℝ) := lt_trans hb lt
  have ab : 1 < (b:ℝ)⁻¹ * a := (one_lt_inv_mul₀ hb).mpr lt
  refine tail_contradiction (c := c) ab
    (mul_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)) (by positivity : 0 < scale₀)) ?_
  intro u hu
  rw [mul_assoc]
  refine (interval_product hu.le).trans ((h _ (mul_pos (Real.sqrt_pos.mpr ha) hu)).trans_eq ?_)
  rw [mul_pow,Real.sq_sqrt ha.le]
  congr 1
  ring

theorem tail_support {b : ℝ≥0} {c : ℝ} (hb : 0 < (b:ℝ))
    (h : ∀ s : ℝ, 0 < s → m₀(s) ≤ Real.exp (c - s^2 / (2*(b:ℝ)))) :
    ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ b := by
  obtain ⟨u,_,l,t⟩ := exists_seq_strictAnti_tendsto b
  have k : ∀ᵐ v ∂(ρ : Measure ℝ≥0), ∀ n, v < u n := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    simpa [not_lt,Ici] using tail_null hb (l n) h
  exact k.mono fun v hv => ge_of_tendsto t (Eventually.of_forall fun n => (hv n).le)

end HeightGeometry.Scales
