import PrimeRigidity
import MarkedFrobenius

/-!
# The four-point equations modulo every power of p

The fourth mark is pi−1. At modulus p^(n+1) the equations
admit a solution with nonzero reduction exactly when p^n
divides i. No choice of a particular Frobenius lift is needed.
-/
noncomputable section
open Finset JetGeometry

namespace ArithmeticLine.Harmonic

variable {p s k : ℕ}

private theorem unit_mod (hp : p.Prime) (n : ℕ)
    (σ : ZMod (p^(n+1)) →+* ZMod p) (x : ZMod (p^(n+1))) (ne : σ x ≠ 0) :
    IsUnit x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at ne ⊢
  rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff] at ne
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff (by omega),Nat.coprime_comm]
  exact hp.coprime_iff_not_dvd.mpr ne

/-- The allowable mark is unique at each finite order. The coefficients may
depend on the mark and on the order. -/
theorem prime_orders (hp : p.Prime) (large : 2 < p) (deg : k+s = p)
    (sep : s < k) (hs : Even s) (hk : Odd k) (n : ℕ) (i : ℤ) :
    let σ := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p)
    (∃ c : ℕ → ZMod (p^(n+1)), ramification s k c (fourth p i : ZMod (p^(n+1))) ∧
      ∃ j ∈ nodes s k, σ (c j) ≠ 0) ↔ (p:ℤ)^n ∣ i := by
  subst p
  let p := k+s
  have : Fact (Nat.Prime (k+s)) := ⟨hp⟩
  intro σ
  have hu : σ (fourth p i : ZMod (p^(n+1))) = -1 := by
    rw [map_intCast,fourth,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,
      CharP.cast_eq_zero (ZMod p) p,zero_mul,zero_sub]
  rw [prime_lift_iff sep hs hk large σ (unit_mod hp n σ) hu,eq_neg_iff_add_eq_zero]
  have pn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : (fourth p i : ZMod (p^(n+1))) + 1 = (((p:ℤ)*i : ℤ) : ZMod (p^(n+1))) := by
    simp [fourth]
  rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,pow_succ',mul_dvd_mul_iff_left pn]

end ArithmeticLine.Harmonic
