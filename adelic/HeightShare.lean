import MovingBound

/-!
# Compare the divisor scale with the height scale

Divide both costs by the sum of the two scales. The
coefficient of the height remains in the unit interval.
It is zero when the divisor dominates every finite rate.
-/

noncomputable section
open Filter Topology
namespace JetGeometry

variable (n : ℕ → ℕ)
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))
local notation "S(" k ")" => (H(k) + Real.log (n k))

def heightShare : ℝ := limUnder U (fun k => H(k) / S(k))

theorem share_limit (pos : ∀ k, 0 < n k) :
    heightShare n ∈ Set.Icc (0:ℝ) 1 ∧ Tendsto (fun k => S(k)) U atTop ∧
      Tendsto (fun k => H(k)/S(k)) U (𝓝 (heightShare n)) ∧
      Tendsto (fun k => Real.log (n k)/S(k)) U (𝓝 (1-heightShare n)) := by
  let f := fun k => H(k)/S(k)
  have up (k) : 0 ≤ Real.log (n k) := Real.log_nonneg (by exact_mod_cast pos k)
  have high (k) : H(k) ≤ S(k) := le_add_of_nonneg_right (up k)
  have big (k) : 0 < S(k) := lt_of_lt_of_le (by positivity) (high k)
  obtain ⟨l,mem,lim⟩ := isCompact_Icc.ultrafilter_le_nhds (s := Set.Icc (0:ℝ) 1)
    ((U).map f) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      change ∀ᶠ k in U, H(k)/S(k) ∈ Set.Icc (0:ℝ) 1
      exact Eventually.of_forall fun k => ⟨div_nonneg (by positivity) (big k).le,
        (div_le_one (big k)).mpr (high k)⟩)
  rw [Ultrafilter.coe_map] at lim
  have left : Tendsto f U (𝓝 l) := lim
  rw [show heightShare n = l from left.limUnder_eq]
  refine ⟨mem,tendsto_atTop_mono high tendsto_factorial_hyperfilter,left,?_⟩
  refine (left.const_sub 1).congr fun k => ?_
  change 1 - H(k)/S(k) = _
  rw [← div_self (big k).ne',← sub_div,add_sub_cancel_left]

theorem share_rate {a : ℝ} (rate : Tendsto (fun k => Real.log (n k)/H(k)) U (𝓝 a))
    (pos : 0 ≤ a) : heightShare n = 1 / (1+a) := by
  unfold heightShare
  have lim := (rate.const_add 1).inv₀ (by positivity)
  rw [one_div]
  refine Tendsto.limUnder_eq (lim.congr fun k => ?_)
  have hp : H(k) ≠ 0 := by positivity
  rw [← div_self hp,← add_div,inv_div]

theorem share_infinite (rate : Tendsto (fun k => Real.log (n k)/H(k)) U atTop) :
    heightShare n = 0 := by
  unfold heightShare
  have l : Tendsto (fun k => 1 + Real.log (n k)/H(k)) U atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) rate
  refine Tendsto.limUnder_eq (l.inv_tendsto_atTop.congr fun k => ?_)
  change (1 + Real.log (n k)/H(k))⁻¹ = _
  rw [← div_self (by positivity : H(k) ≠ 0),← add_div,inv_div]

end JetGeometry
