import ResidueLimit

/-!
# A monotone expansion of residue values

The leading term is the limit. After subtracting the leading
term, the scaled deficit increases to the height of the nearest
lift. Consecutive deficits control the distance between lifts.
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

/-- The coefficient obtained after subtraction of the limit. -/
def residueSlope (n : ℕ) : ℝ := n*(V₀ - residueValue τ n)/2

private def excess (x : X) : ℝ := dist τ (X.reduce x)^2 - (‖τ‖^2 - V₀)

private theorem excess_nonneg {x : X} (hx : IsCentered x) : 0 ≤ excess τ x := by
  have le := lift_minimum 0 0 τ hx
  rw [NNReal.coe_zero,mul_zero,zero_mul,add_zero] at le
  exact sub_nonneg.mpr ((le_add_of_nonneg_right (sq_nonneg _)).trans le)

private theorem slope_test {x : X} (hx : IsCentered x) {n : ℕ} (hn : 0 < n) :
    residueSlope τ n + n*dist q(n) x^2/2 ≤ n*excess τ x/2 + lipschitzHeight n x := by
  have h := lift_minimum n (n:ℝ≥0)⁻¹ τ hx
  rw [NNReal.coe_inv,NNReal.coe_natCast] at h
  have u := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ))
  have cancel : (n:ℝ)*(2*(n:ℝ)⁻¹*lipschitzHeight n x) = 2*lipschitzHeight n x := by
    field_simp
  rw [mul_add (n:ℝ) (dist τ (X.reduce x)^2),cancel] at u
  unfold residueSlope residueValue excess
  linarith only [u]

private theorem slope_hit {n : ℕ} (hn : 0 < n) :
    residueSlope τ n = n*excess τ q(n)/2 + lipschitzHeight n q(n) := by
  have h := lift_cost n (n:ℝ≥0)⁻¹ τ
  rw [NNReal.coe_inv,NNReal.coe_natCast] at h
  have u := congrArg ((n:ℝ) * ·) h
  have cancel : (n:ℝ)*(2*(n:ℝ)⁻¹*lipschitzHeight n q(n)) = 2*lipschitzHeight n q(n) := by
    field_simp
  rw [mul_add,cancel] at u
  unfold residueSlope residueValue excess
  linarith only [u]

theorem slope_distance {n m : ℕ} (hn : 0 < n) (le : n ≤ m) :
    residueSlope τ n + n*dist q(n) q(m)^2/2 ≤ residueSlope τ m := by
  rw [slope_hit τ (hn.trans_le le)]
  apply (slope_test τ (x := q(m)) inferInstance hn).trans
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast le) (excess_nonneg τ inferInstance)) (by norm_num))
    (lipschitzHeight_mono (by exact_mod_cast le))

theorem slope_mono : Monotone (residueSlope τ) := by
  intro n m le
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp only [residueSlope,Nat.cast_zero,zero_mul,zero_div]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (lift_bound τ m))) (by norm_num)
  exact (le_add_of_nonneg_right (by positivity)).trans (slope_distance τ hn le)

theorem slope_height (b : ℝ) :
    HeightLE p₀ b ↔ ∀ n : ℕ, residueSlope τ n ≤ b := by
  constructor
  · intro h n
    have le := h n
    rw [mul_zero,add_zero] at le
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simpa only [residueSlope,Nat.cast_zero,zero_mul,zero_div] using
        (lipschitzHeight_nonneg.trans le)
    have hit : excess τ p₀ = 0 := by
      unfold excess
      rw [lift_cost,NNReal.coe_zero,mul_zero,zero_mul,add_zero,sub_self]
    have ht := slope_test τ (x := p₀) inferInstance hn
    rw [hit,mul_zero,zero_div,zero_add] at ht
    exact ((le_add_of_nonneg_right (by positivity)).trans ht).trans le
  intro cap
  apply (residue_limit τ (a := V₀) (b := b) le_rfl ?_).2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have le := cap n
  unfold residueSlope at le
  field_simp
  linarith only [le]

end HeightGeometry
