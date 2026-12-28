import ExactOrder
import PrimeSquare

/-!
# The obstruction on the double cover at the next order

Let L(X) = X(X−1)(X−z). A map of the form (G(X),yT(X))
must satisfy L(G)=L T². At zero the order of G forces
T(0)²=0. Modulo p³ this would force T(0) to vanish modulo
p², contrary to the exact order on the special lift.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}

local notation "L" z:max => (X * (X-1) * (X-C z))

/-- Order at least two at zero forces a square-zero ordinate coefficient. -/
theorem ordinate_square {G T : R[X]} {z : R} (unit : IsUnit z) (order : X^2 ∣ G)
    (cover : (L z).comp G = L z * T^2) : T.eval 0 ^ 2 = 0 := by
  have d : X^2 ∣ L z * T^2 := by
    rw [← cover,mul_comp,mul_comp,X_comp]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left order _) _
  have der := pow_sub_one_dvd_derivative_of_pow_dvd d
  have f := eval_eq_zero_of_dvd_of_eval_eq_zero der (x := 0) (by norm_num)
  have e : z * T.eval 0 ^ 2 = 0 := by simpa [derivative_mul] using f
  exact unit.mul_left_cancel (e.trans (mul_zero _).symm)

variable [Fact p.Prime]

theorem prime_power_unit {m : ℕ} (pos : 0 < m) (σ : ZMod (p^m) →+* ZMod p)
    (x : ZMod (p^m)) (nz : σ x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x] at nz ⊢
  rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff] at nz
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff pos,Nat.coprime_comm]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr nz

/-- Every polynomial with zero reduction has square zero modulo p². -/
theorem square_kernel (σ : ZMod (p^2) →+* ZMod p)
    (H : (ZMod (p^2))[X]) (red : H.map σ = 0) : H^2 = 0 := by
  have d : C (p:ZMod (p^2)) ∣ H := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    exact (residue σ).2 _ (by rw [← coeff_map,red,coeff_zero])
  obtain ⟨J,rfl⟩ := d
  have sq : (p:ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  rw [mul_pow,← map_pow,sq,map_zero,zero_mul]

/-- A square-zero element modulo p³ has zero image modulo p². -/
theorem square_zero_descends (τ : ZMod (p^3) →+* ZMod (p^2)) (x : ZMod (p^3))
    (sq : x^2 = 0) : τ x = 0 := by
  have hp := (Fact.out : p.Prime)
  have d : p^3 ∣ x.val^2 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_pow,ZMod.natCast_zmod_val,sq]
  have e := hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 3 ≠ 0)).trans d)
  obtain ⟨k,hk⟩ := e
  rw [hk,mul_pow,show p^3 = p^2*p from pow_succ p 2,mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)] at d
  rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff]
  exact hk ▸ (show p^2 ∣ p*k by rw [pow_two]; exact mul_dvd_mul_left p (hp.dvd_of_dvd_pow d))

end ArithmeticLine.Legendre
