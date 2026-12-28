import MixedContact
import DoubleCover

/-!
# The ordinate at a branch point

A balanced four-point lift modulo p² has exact order s+1
at zero. Its compatible ordinate yT(X) satisfies T(0) ≠ 0.
Indeed T(0) = 0 would force at least one more order on the
line. The nonzero value is an obstruction at the next order.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}

local notation "L" z:max => (X * (X-1) * (X-C z))

/-- The order at zero cannot exceed the assigned order. -/
theorem exact_zero [CharP K p] (eq : p = 2*s+1)
    (σ : R →+* K) (ker : ∀ x, (p:R)*x = 0 ↔ σ x = 0)
    (res : ∀ x, σ x = 0 → (p:R) ∣ x)
    (units : ∀ j : ℕ, 0 < j → j ≤ s+1 → IsUnit (j:R))
    {z : R} (nz : σ z ≠ 0) (no : σ z ≠ 1) {G : R[X]}
    (red : G.map σ = X^p) (deg : G.natDegree ≤ 3*s+1)
    (one : (X-1)^(s+1) ∣ G-1) (other : (X-C z)^(s+1) ∣ G-C z) :
    ¬X^(s+2) ∣ G := by
  obtain ⟨Q,b,rfl⟩ := (residue_correction eq σ ker res G).mp ⟨red,deg⟩
  intro h
  have low := (pow_dvd_pow X (Nat.le_succ (s+1))).trans h
  have link := mixed_contacts eq nz no σ ker (fun i a t => units i a (by omega)) rfl Q b
  obtain ⟨ord,_,_,shape,_⟩ := link.mp ⟨low,one,other⟩
  have more := divided_contact σ ker units Q 0 0
  simp only [map_zero,sub_zero] at more
  have high := (more.mp h).2
  rw [shape,pow_succ X s,mul_pow,mul_pow,← mul_assoc,mul_comm (C _),mul_assoc,
    mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero s X_ne_zero)] at high
  have vanish := eval_eq_zero_of_dvd_of_eval_eq_zero high (x := 0) (by simp)
  simp [nz,ord] at vanish

/-- A zero constant coefficient of T forces another order of contact.
This implication requires only the square-zero reduction property. -/
theorem extra_order {z : R} {G T : R[X]} (pos : 0 < s)
    (nil : (T-(L z)^s)^2 = 0) (cover : (L z).comp G = L z * T^2)
    (c1 : IsCoprime X (G-1)) (cz : IsCoprime X (G-C z)) (zero : T.eval 0 = 0) :
    X^(s+2) ∣ G := by
  have xd : X ∣ L z := (dvd_mul_right X (X-1)).trans (dvd_mul_right _ _)
  have xt : X ∣ T := by
    simpa using (dvd_iff_isRoot.mpr (show T.IsRoot 0 from zero))
  have diff : X ∣ T-(L z)^s := dvd_sub xt (xd.trans (dvd_pow_self _ pos.ne'))
  have all : X^(s+2) ∣ L z * T^2 := by
    rw [square_step nil]
    refine dvd_add ((pow_dvd_pow X (show s+2 ≤ 2*s+1 by omega)).trans
      (pow_dvd_pow_of_dvd xd _)) ?_
    rw [pow_succ X (s+1)]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd xd _) (dvd_mul_of_dvd_right diff _)
  rw [← cover,mul_comp,mul_comp,sub_comp,sub_comp,X_comp,one_comp,C_comp] at all
  exact c1.pow_left.dvd_of_dvd_mul_right (cz.pow_left.dvd_of_dvd_mul_right all)

end ArithmeticLine.Legendre
