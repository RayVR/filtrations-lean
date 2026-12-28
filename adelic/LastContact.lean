import LegendreCoefficient

/-!
# Interpolation at a single point

A polynomial of degree below s can fit s prescribed Taylor
coefficients at u. It fits the next coefficient exactly if
that coefficient is zero.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {K : Type} [Field K] {p s : ℕ}

/-- The prescribed first s Taylor coefficients determine the polynomial. -/
theorem fit (u : K) (f : K[X]) (pos : 0 < s) :
    ∃! B : K[X], B.natDegree < s ∧ (X-C u)^s ∣ B-f := by
  let q := (X-C u)^s
  have monic : q.Monic := (monic_X_sub_C u).pow s
  have size : q.natDegree = s := by simp [q]
  have ne : q ≠ 1 := fun eq => by rw [eq,natDegree_one] at size; omega
  refine ⟨f %ₘ q,⟨(natDegree_modByMonic_lt f monic ne).trans_eq size,
    dvd_modByMonic_sub f q⟩,fun B pair => ?_⟩
  have small : B.degree < q.degree := by
    rw [degree_eq_natDegree monic.ne_zero,size]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast pair.1)
  exact ((modByMonic_eq_self_iff monic).mpr small).symm.trans
    (modByMonic_eq_of_dvd_sub monic pair.2)

/-- Extending the contact by one order costs exactly one Taylor coefficient. -/
theorem last_contact {u : K} {B f : K[X]} (small : B.natDegree < s)
    (fit : (X-C u)^s ∣ B-f) :
    (X-C u)^(s+1) ∣ B-f ↔ (taylor u f).coeff s = 0 := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff] at fit ⊢
  have eq : (taylor u (B-f)).coeff s = -(taylor u f).coeff s := by
    rw [map_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt ((natDegree_taylor B u).trans_lt small),
      zero_sub]
  constructor
  · intro h
    exact neg_eq_zero.mp (eq.symm.trans (h s (by omega)))
  intro z i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · rw [eq,z,neg_zero]
  exact fit i lt

end ArithmeticLine.Legendre
