import NormalizedIntegral
import LegendreCoefficient

/-!
# The normalized divided derivative of a four-point map

Contact at the three finite sections forces the divided derivative
to be a multiple of the s-th power of the Legendre cubic. Its
coefficient at degree p−1 is one. This fixes the scalar and requires
the Hasse invariant to be nonzero.

The differential equation for the correction is also equation (4.6)
in Buium, Lie invariant Frobenius lifts and deformation of the Hasse
polynomial, arXiv:1805.09636v2.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {K : Type} [Field K] {p s : ℕ}

variable {u : K}

local notation "F" u:max => (X * (X-1) * (X-C u))

private theorem size (u : K) (s : ℕ) : ((F u)^s).natDegree = 3*s := by
  have h : (X-1:K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:K)
  have n : (X-1:K[X]) ≠ 0 := fun e => by rw [e,natDegree_zero] at h; contradiction
  rw [natDegree_pow,natDegree_mul (mul_ne_zero X_ne_zero n) (X_sub_C_ne_zero u),
    natDegree_mul X_ne_zero n,natDegree_X,h,natDegree_X_sub_C]
  omega

private theorem triple (nz : u ≠ 0) (no : u ≠ 1) {W : K[X]} (bound : W.natDegree ≤ 3*s)
    (z : X^s ∣ W) (o : (X-1)^s ∣ W) (t : (X-C u)^s ∣ W) :
    ∃ a : K, W = C a * (F u)^s := by
  have d : (F u)^s ∣ W := by
    have zo : IsCoprime (X:K[X]) (X-1) := ⟨1,-1,by ring⟩
    have zu : IsCoprime X (X-C u) := by
      simpa using isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr nz.symm))
    have ou : IsCoprime (X-1) (X-C u) := by
      simpa using isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr no.symm))
    rw [mul_pow]
    refine ((zu.mul_left ou).pow (m:=s) (n:=s)).mul_dvd ?_ t
    rw [mul_pow]
    exact zo.pow.mul_dvd z o
  obtain ⟨J,rfl⟩ := d
  by_cases h : J = 0
  · exact ⟨0,by rw [h,mul_zero,map_zero,zero_mul]⟩
  have hn : F u ≠ 0 := by
    intro e
    have m := size u 1
    rw [e,pow_one,natDegree_zero] at m
    omega
  rw [natDegree_mul (pow_ne_zero s hn) h,size] at bound
  exact ⟨J.coeff 0,by rw [mul_comm,← eq_C_of_natDegree_eq_zero (show J.natDegree = 0 by omega)]⟩

variable [CharP K p]

/-- Normalization follows from one coefficient of the derivative. -/
theorem divided_shape (eq : p = 2*s+1) (nz : u ≠ 0) (no : u ≠ 1)
    {H : K[X]} (deg : H.natDegree ≤ 3*s+1) :
    let W := X^(p-1) + derivative H
    (X^s ∣ W ∧ (X-1)^s ∣ W ∧ (X-C u)^s ∣ W) ↔
    hasse s u ≠ 0 ∧ W = C (hasse s u)⁻¹ * (F u)^s := by
  intro W
  constructor
  · rintro ⟨z,o,t⟩
    have bound : W.natDegree ≤ 3*s :=
      (natDegree_add_le _ _).trans (max_le (by rw [natDegree_X_pow]; omega)
        ((natDegree_derivative_le _).trans (by omega)))
    obtain ⟨a,h⟩ := triple nz no bound z o t
    have top : W.coeff (2*s) = 1 := by
      unfold W
      rw [coeff_add,coeff_X_pow,ite_eq_left (by omega),coeff_derivative,
        ← Nat.cast_succ,show (2*s).succ = p by omega,CharP.cast_eq_zero K p,mul_zero,add_zero]
    rw [h,coeff_C_mul] at top
    change a * hasse s u = 1 at top
    have hn := right_ne_zero_of_mul_eq_one top
    exact ⟨hn,by rw [h,show a = (hasse s u)⁻¹ from eq_inv_of_mul_eq_one_left top]⟩
  rintro ⟨_,h⟩
  rw [h,mul_pow,mul_pow]
  have left := dvd_mul_right ((X:K[X])^s * (X-1)^s) ((X-C u)^s)
  exact ⟨dvd_mul_of_dvd_right ((dvd_mul_right _ _).trans left) _,
    dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans left) _,dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩

/-- For an ordinary parameter there is exactly one primitive with zero
values at both finite fixed endpoints. -/
theorem ordinary_integral (eq : p = 2*s+1) (ord : hasse s u ≠ 0) :
    ∃! H : K[X], H.natDegree ≤ 3*s+1 ∧ H.eval 0 = 0 ∧ H.eval 1 = 0 ∧
      X^(p-1) + derivative H = C (hasse s u)⁻¹ * (F u)^s := by
  let f := C (hasse s u)⁻¹ * (F u)^s - X^(p-1)
  have bound : f.natDegree < 3*s+1 := by
    apply (natDegree_sub_le _ _).trans_lt
    exact max_lt ((natDegree_C_mul_le _ _).trans_lt (by rw [size]; omega))
      (by rw [natDegree_X_pow]; omega)
  have zero : f.coeff (p-1) = 0 := by
    rw [show p-1 = 2*s by omega] at *
    unfold f
    rw [coeff_sub,coeff_C_mul,coeff_X_pow,ite_eq_left (by omega)]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ ord)
  obtain ⟨H,b,z,o,d⟩ := integrate_below (p := p) (by omega) (by omega) (by omega) bound zero
  refine ⟨H,⟨b,z,o,by rw [d]; exact add_sub_cancel _ _⟩,?_⟩
  rintro J ⟨bj,zj,oj,dj⟩
  apply integral_unique (p := p) (by omega) (by omega) (zj.trans z.symm) (oj.trans o.symm)
  rw [d]
  exact eq_sub_of_add_eq' dj

end ArithmeticLine.Legendre
