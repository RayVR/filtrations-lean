import CoverClassification

/-!
# Cancellation above a residue field

A polynomial over ℤ/pⁿ with nonzero reduction acts injectively
by multiplication. A Bézout identity over the residue field lifts
because its error is nilpotent.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

namespace CoverLift

open nonZeroDivisors

variable [Fact p.Prime] {m : ℕ}
local notation "A" => ZMod (p^m)

theorem polynomial_cancel (pos : 0 < m) (σ : A →+* ZMod p) {T : A[X]}
    (nonzero : T.map σ ≠ 0) {P Q : A[X]} (h : T*P = T*Q) : P = Q := by
  obtain ⟨i,nz⟩ : ∃ i, σ (T.coeff i) ≠ 0 := by
    by_contra! bad
    exact nonzero (by ext j; rw [coeff_map,bad,coeff_zero])
  have unit := prime_power_unit pos σ _ nz
  have regular : T ∈ (A[X])⁰ := by
    by_contra bad
    obtain ⟨a,ne,zero⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp bad
    rw [smul_eq_C_mul] at zero
    apply ne
    apply unit.mul_right_cancel
    rw [← coeff_C_mul,zero,coeff_zero,zero_mul]
  exact sub_eq_zero.mp (regular.1 (P-Q) (by rw [mul_sub,h,sub_self]))

theorem polynomial_unit (σ : A →+* ZMod p) {P : A[X]}
    (one : P.map σ = 1) : IsUnit P := by
  have nil : IsNilpotent (P-1) := by
    have d : C (p:A) ∣ P-1 := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      have zero : σ ((P-1).coeff i) = 0 := by
        rw [← coeff_map,Polynomial.map_sub,one,Polynomial.map_one,sub_self,coeff_zero]
      rw [← ZMod.natCast_zmod_val ((P-1).coeff i),map_natCast,ZMod.natCast_eq_zero_iff] at zero
      rw [← ZMod.natCast_zmod_val ((P-1).coeff i)]
      exact map_dvd (Nat.castRingHom A) zero
    obtain ⟨H,h⟩ := d
    refine ⟨m,?_⟩
    have c : (p:A)^m = 0 := by rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    rw [h,mul_pow,← map_pow,c,map_zero,zero_mul]
  simpa using nil.isUnit_one_add

theorem lift_bezout (σ : A →+* ZMod p) {P Q : A[X]}
    (cop : IsCoprime (P.map σ) (Q.map σ)) : IsCoprime P Q := by
  obtain ⟨a,b,h⟩ := cop
  obtain ⟨B,rfl⟩ := Polynomial.map_surjective σ (ZMod.ringHom_surjective σ) a
  obtain ⟨E,rfl⟩ := Polynomial.map_surjective σ (ZMod.ringHom_surjective σ) b
  have unit : IsUnit (B*P+E*Q) := by
    apply polynomial_unit σ
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,h]
  obtain ⟨t,ht⟩ := unit.exists_left_inv
  exact ⟨t*B,t*E,by rw [mul_assoc,mul_assoc,← mul_add,ht]⟩

end CoverLift
end ArithmeticLine.Legendre
