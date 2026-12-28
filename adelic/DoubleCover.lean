import BranchContact

/-!
# A compatible map on the affine double cover

Write L(X) = X(X−1)(X−z) and G for the lift on the line.
The pair (G(X), yT(X)) preserves y² = L(X) exactly when
L(G) = LT². The reduction T = L^s gives y^p on the curve.
Over a square-zero extension this identity is equivalent to
the three finite contact conditions.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}

local notation "L" z:max => (X * (X-1) * (X-C z))

theorem square_step {D T : R[X]} (nil : (T-D^s)^2 = 0) :
    D*T^2 = D^(2*s+1) + D^(s+1) * (2*(T-D^s)) := by
  rw [pow_succ D (2*s),pow_mul' D 2 s,pow_succ D s]
  linear_combination D * nil

/-- Modulo the square of the ideal, division by the branch polynomial
and completion of the square give the same condition. -/
theorem branch_square (σ : R →+* K)
    (nil : ∀ H : R[X], H.map σ = 0 → H^2 = 0) (two : IsUnit (2:R))
    {D Z : R[X]} (ne : D.map σ ≠ 0) (red : Z.map σ = (D.map σ)^(2*s+1)) :
    D^(s+1) ∣ Z ↔ ∃ T : R[X], T.map σ = (D.map σ)^s ∧ Z = D*T^2 := by
  constructor
  · rintro ⟨J,rfl⟩
    have h : J.map σ = (D.map σ)^s := by
      rw [Polynomial.map_mul,Polynomial.map_pow,show 2*s+1 = s+1+s by omega,
        pow_add _ (s+1) s] at red
      exact mul_left_cancel₀ (pow_ne_zero (s+1) ne) red
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp two
    have half : (2:R[X])*C b = 1 := by
      rw [mul_comm,← show C (2:R) = (2:R[X]) by rw [map_ofNat],← map_mul,hb,map_one]
    let T := D^s + C b * (J-D^s)
    have t : T.map σ = (D.map σ)^s := by
      simp only [T,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,h,
        sub_self,mul_zero,add_zero]
    refine ⟨T,t,?_⟩
    rw [square_step (nil (T-D^s) (by rw [Polynomial.map_sub,t,Polynomial.map_pow,sub_self])),
      show T-D^s = C b * (J-D^s) by unfold T; ring,← mul_assoc (2:R[X]),half,one_mul,
      show 2*s+1 = s+1+s by omega,pow_add D (s+1) s]
    ring
  rintro ⟨T,t,rfl⟩
  rw [square_step (nil (T-D^s) (by rw [Polynomial.map_sub,t,Polynomial.map_pow,sub_self]))]
  exact dvd_add (pow_dvd_pow D (by omega)) (dvd_mul_right _ _)

/-- The affine double cover condition uses the normalized Frobenius action
on the ordinate. It asks for a polynomial correction at the branch points. -/
theorem double_cover [Fact p.Prime] [CharP K p] (eq : p = 2*s+1)
    (σ : R →+* K) (units : ∀ x, σ x ≠ 0 → IsUnit x)
    (nil : ∀ H : R[X], H.map σ = 0 → H^2 = 0) (two : IsUnit (2:R))
    {z : R} (nz : σ z ≠ 0) (no : σ z ≠ 1) (fixed : (σ z)^p = σ z)
    {G : R[X]} (red : G.map σ = X^p) :
    (X^(s+1) ∣ G ∧ (X-1)^(s+1) ∣ G-1 ∧ (X-C z)^(s+1) ∣ G-C z) ↔
    ∃ T : R[X], T.map σ = (L (σ z))^s ∧ (L z).comp G = L z * T^2 := by
  have mapL : (L z).map σ = L (σ z) := by simp
  have ne : (L z).map σ ≠ 0 := by
    have n : (X-1:K[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:K)
    rw [mapL]
    exact mul_ne_zero (mul_ne_zero X_ne_zero n) (X_sub_C_ne_zero _)
  have e : ((L z).comp G).map σ = ((L z).map σ)^(2*s+1) := by
    rw [Polynomial.map_comp,mapL,red,← eq,mul_comp,mul_comp,sub_comp,sub_comp,X_comp,
      C_comp,one_comp,mul_pow,mul_pow,sub_pow_char,sub_pow_char,one_pow,← map_pow,fixed]
  rw [← branch_contacts σ units nz no fixed (by omega) red,branch_square σ nil two ne e,mapL]

end ArithmeticLine.Legendre
