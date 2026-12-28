import HarmonicFactors

/-!
# The two orders of composition differ at precision q²

With local coefficients A/B and C/D and orders k and l, the
first possible discrepancy after multiplication by denominators is
A C^k D B^l − C A^l B D^k. It has q-adic order exactly one.
-/
noncomputable section
open Finset Polynomial

namespace ArithmeticLine.Harmonic

variable {F : Type} [Field F] {s k t l q : ℕ}

variable [Fact q.Prime]

private theorem factor_commutator {A B C D : ℤ} (hk : 2 ≤ k)
    (ha : (A : ZMod q) ≠ 0) (hb : (B : ZMod q) ≠ 0) (hd : (D : ZMod q) ≠ 0)
    (hc : ∃ a : ℤ, C = (q:ℤ)*a ∧ (a : ZMod q) ≠ 0) (l : ℕ) :
    let δ := A*C^k*(D*B^l)-C*A^l*(B*D^k)
    (q:ℤ) ∣ δ ∧ ¬ (q:ℤ)^2 ∣ δ := by
  obtain ⟨a,rfl,na⟩ := hc
  have left : (q:ℤ)^2 ∣ A*((q:ℤ)*a)^k*(D*B^l) := by
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _
  have right : (q:ℤ) ∣ (q:ℤ)*a*A^l*(B*D^k) := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  refine ⟨dvd_sub ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans left) right,fun bad => ?_⟩
  have d := (dvd_sub_right left).mp bad
  have nz : (q:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  rw [pow_two,mul_assoc (q:ℤ),mul_assoc (q:ℤ),mul_dvd_mul_iff_left nz] at d
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  push_cast at zero
  exact mul_ne_zero (mul_ne_zero na (pow_ne_zero _ ha))
    (mul_ne_zero hb (pow_ne_zero _ hd)) zero

/-- The coefficient discrepancy occurs even if the smaller degree is composite. -/
theorem leading_discrepancy (small : k+s < q) (hk : 2 ≤ k)
    (degree : l+t = q) (ht : Even t) (hl : Odd l) (pos : 0 < t) (sep : t < l) :
    let A := -nodeFactor s k 0
    let B := nodeFactor s k k
    let C := -nodeFactor t l 0
    let D := nodeFactor t l l
    let δ := A*C^k*(D*B^l)-C*A^l*(B*D^k)
    (q:ℤ) ∣ δ ∧ ¬ (q:ℤ)^2 ∣ δ := by
  obtain ⟨a,h,nz⟩ := zero_factor degree ht hl
  refine factor_commutator hk ?_ (small_factor small (by omega)) (first_factor degree pos sep)
    ⟨-a,by rw [h,mul_neg],?_⟩ l
  · rw [Int.cast_neg,neg_ne_zero]
    exact small_factor small (by omega)
  rw [Int.cast_neg,neg_ne_zero]
  exact nz

theorem unequal_leading [CharZero F] (small : k+s < q) (hk : 2 ≤ k)
    (degree : l+t = q) (ht : Even t) (hl : Odd l) (pos : 0 < t) (sep : t < l) :
    let a := -(nodeFactor s k 0 : F) / nodeFactor s k k
    let b := -(nodeFactor t l 0 : F) / nodeFactor t l l
    a*b^k ≠ b*a^l := by
  dsimp only
  intro e
  rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (Int.cast_ne_zero.mpr (factor_ne _ _ _))
      (pow_ne_zero _ (Int.cast_ne_zero.mpr (factor_ne _ _ _))))
      (mul_ne_zero (Int.cast_ne_zero.mpr (factor_ne _ _ _))
        (pow_ne_zero _ (Int.cast_ne_zero.mpr (factor_ne _ _ _))))] at e
  apply (leading_discrepancy small hk degree ht hl pos sep).2
  have zero : -nodeFactor s k 0*(-nodeFactor t l 0)^k*
        (nodeFactor t l l*nodeFactor s k k^l) -
      -nodeFactor t l 0*(-nodeFactor s k 0)^l*(nodeFactor s k k*nodeFactor t l l^k) = 0 := by
    apply Int.cast_injective (α := F)
    push_cast
    exact sub_eq_zero.mpr e
  rw [zero]
  exact dvd_zero _

end ArithmeticLine.Harmonic
