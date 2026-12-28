import LastContact

/-!
# Contact with a fourth marked section

The fixed sections at zero and one require a factor (X(X−1))^(s+1).
Modulo (X−u)^p its inverse is (X(X−1))^s divided by (u(u−1))^p.
This leaves one interpolation condition on a polynomial of degree
less than s.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {K : Type} [Field K] {p s : ℕ}

local notation "D" => (X * (X-1) : K[X])

private theorem factor_degree : natDegree D = 2 := by
  have h : (X-1:K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:K)
  have n : (X-1:K[X]) ≠ 0 := fun e => by rw [e,natDegree_zero] at h; contradiction
  rw [natDegree_mul X_ne_zero n,natDegree_X,h]

/-- The conditions at zero, one and infinity leave precisely s coefficients. -/
theorem three_sections (pos : 0 < s) (H : K[X]) :
    (H.natDegree ≤ 3*s+1 ∧ X^(s+1) ∣ H ∧ (X-1)^(s+1) ∣ H) ↔
      ∃ B : K[X], B.natDegree < s ∧ H = D^(s+1) * B := by
  have size : (D^(s+1)).natDegree = (s+1)*2 := by rw [natDegree_pow,factor_degree]
  constructor
  · rintro ⟨bound,hz,ho⟩
    have cp : IsCoprime (X:K[X]) (X-1) := ⟨1,-1,by ring⟩
    have d : D^(s+1) ∣ H := by rw [mul_pow]; exact cp.pow.mul_dvd hz ho
    obtain ⟨B,rfl⟩ := d
    refine ⟨B,?_,rfl⟩
    by_cases b : B = 0
    · simpa [b] using pos
    have ne : D^(s+1) ≠ 0 := fun e => by rw [e,natDegree_zero] at size; omega
    rw [natDegree_mul ne b,size] at bound
    omega
  rintro ⟨B,small,rfl⟩
  refine ⟨natDegree_mul_le.trans (by rw [size]; omega),?_⟩
  rw [mul_pow]
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩

private theorem divide_contact {P Q G B : K[X]} {d : K} (nd : d ≠ 0)
    (pair : P ∣ Q*G-C d) (v : K) :
    P ∣ Q * B - C v ↔ P ∣ B - C (v/d)*G := by
  have eq : C (v/d) * C d = C v := by rw [← map_mul,div_mul_cancel₀ _ nd]
  constructor
  · intro h
    have h' := (h.mul_right G).sub (pair.mul_right B)
    have rel : Q * B * G - C v * G - (Q * G - C d)*B =
        C d * (B - C (v/d) * G) := by
      linear_combination G * eq
    rw [show (Q*B-C v)*G = Q*B*G - C v*G by ring,rel] at h'
    have out := h'.mul_left (C d⁻¹)
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ nd,map_one,one_mul] at out
    exact out
  intro h
  have h' := (h.mul_left Q).add (pair.mul_left (C (v/d)))
  convert h' using 1
  linear_combination eq

/-- A polynomial inverse modulo the prescribed order, with no expansion of
the rational function into an infinite series. -/
theorem fourth_contact [Fact p.Prime] [CharP K p] (eq : p = 2*s+1)
    {u : K} (nz : u ≠ 0) (no : u ≠ 1) (v : K) (B : K[X]) {n : ℕ} (le : n ≤ p) :
    (X-C u)^n ∣ D^(s+1) * B - C v ↔
    (X-C u)^n ∣ B - C (v/(u*(u-1))^p) * D^s := by
  have nd := pow_ne_zero p (mul_ne_zero nz (sub_ne_zero.mpr no))
  apply divide_contact nd
  rw [← pow_add,show s+1+s = p by omega,map_pow,← sub_pow_char]
  have d : X-C u ∣ D-C (u*(u-1)) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot]
  exact (pow_dvd_pow _ le).trans (pow_dvd_pow_of_dvd d _)

end ArithmeticLine.Legendre
