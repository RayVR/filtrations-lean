import SplitHeightExact

/-!
# Exponents with prescribed finite congruences

At stage k choose an integer in the progression 1 modulo k!.
Its logarithm approximates a positive rate times k! with
bounded error. Rate zero uses the constant one.
-/

noncomputable section
open Filter Topology NumberField IsDedekindDomain
namespace JetGeometry

theorem congruent_exponents (x : ℕ → ℝ) {a : ℝ} (ha : 0 < a)
    (rate : ∀ k, a * k.factorial ≤ x k) :
    ∃ n : ℕ → ℕ, (∀ k, 0 < n k) ∧ (∀ k, ∃ m : ℕ, n k = 1 + k.factorial * m) ∧
      (∀ k, x k ≤ Real.log (n k)) ∧ ∃ B : ℝ, ∀ k, Real.log (n k) ≤ x k + B := by
  let m (k : ℕ) := ⌈Real.exp (x k) / k.factorial⌉₊
  let n (k : ℕ) := 1 + k.factorial * m k
  have pos (k) : 0 < n k := by unfold n; positivity
  have lo (k) : x k ≤ Real.log (n k) := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast pos k)]
    have l : Real.exp (x k) ≤ k.factorial * (m k : ℝ) :=
      (div_le_iff₀' (by positivity)).mp (Nat.le_ceil _)
    simp only [n,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    linarith
  refine ⟨n,pos,fun k => ⟨m k,rfl⟩,lo,Real.log (2 + 1/a),fun k => ?_⟩
  have upper : (k.factorial : ℝ) * m k ≤ Real.exp (x k) + k.factorial := by
    have l : (m k : ℝ) < Real.exp (x k) / k.factorial + 1 := Nat.ceil_lt_add_one (by positivity)
    have b := (lt_div_iff₀' (by positivity)).mp (sub_lt_iff_lt_add.mpr l)
    linarith only [b]
  have nonneg : 0 ≤ x k := (show 0 ≤ a * k.factorial from by positivity).trans (rate k)
  have le : (k.factorial : ℝ) ≤ Real.exp (x k) / a :=
    (le_div_iff₀' ha).mpr ((rate k).trans (by linarith only [Real.add_one_le_exp (x k)]))
  rw [Real.log_le_iff_le_exp (by exact_mod_cast pos k),Real.exp_add,
    Real.exp_log (by positivity)]
  simp only [n,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  rw [mul_add,← mul_div_assoc,mul_one]
  linarith only [upper,le,Real.one_le_exp_iff.mpr nonneg]

theorem congruent_linear {a : ℝ} (ha : 0 ≤ a) :
    ∃ n : ℕ → ℕ, (∀ k, 0 < n k) ∧ (∀ k, ∃ m : ℕ, n k = 1 + k.factorial * m) ∧
      (∀ k, a * k.factorial ≤ Real.log (n k)) ∧
        ∃ B : ℝ, ∀ k, Real.log (n k) ≤ a * k.factorial + B := by
  rcases ha.eq_or_lt with rfl | pos
  · exact ⟨fun _ => 1,fun _ => Nat.one_pos,fun _ => ⟨0,by simp⟩,by simp,0,by simp⟩
  exact congruent_exponents _ pos fun _ => le_rfl

theorem eventual_congruence {F : Type} [Field F] [NumberField F]
    (m : ℕ → ℕ) (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    ∀ᶠ k in hyperfilter ℕ, 1 - (1 + (k.factorial : 𝓞 F) * m k) ∈ v.asIdeal ^ j := by
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop (v.p ^ j))] with k hk
  obtain ⟨b,hb⟩ := Nat.dvd_factorial (pow_pos v.prime_p.pos j) hk
  have mem : (v.p : 𝓞 F)^j ∈ v.asIdeal ^ j :=
    Ideal.pow_mem_pow (v.natCast_mem_iff.mpr dvd_rfl) j
  rw [hb,Nat.cast_mul,Nat.cast_pow,sub_add_cancel_left]
  exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ mem))

end JetGeometry
