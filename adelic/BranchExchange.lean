import PadicCover

/-!
# Exchange the two nonzero branch points

In the coordinate X = zY the new parameter is 1/z.
The equations below give the precise normalizations of all
three polynomials in this coordinate.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre.CoverLift

variable {R : Type} [CommRing R] {p s : ℕ} {z b : R}
local notation "L" z:max => (X*(X-(1:Polynomial _))*(X-C z))

theorem exchange_cover {N D T : R[X]} (eq : coverEquation N D T z = 0)
    (inv : b*z = 1) (r : R) :
    let M := C z*X
    coverEquation (C r*N.comp M) (C (z*r)*D.comp M)
      (C ((z*r)^2)*T.comp M) b = 0 := by
  intro M
  have ib : C b*C z = (1:R[X]) := by rw [← map_mul,inv,map_one]
  have scale : (L z).comp M = (C z)^3*L b := by
    simp only [mul_comp,sub_comp,X_comp,one_comp,C_comp,M]
    rw [show C z*X-1 = C z*(X-C b) by rw [mul_sub,mul_comm (C z) (C b),ib]]
    ring
  have h := congrArg (fun P : R[X] => P.comp M) eq
  unfold coverEquation at *
  simp only [sub_comp,mul_comp,C_comp,pow_comp,zero_comp,X_comp,one_comp] at h
  have l : M*(M-1)*(M-C z) = (C z)^3*L b := by
    simpa only [mul_comp,sub_comp,X_comp,one_comp,C_comp] using scale
  rw [l] at h
  rw [map_pow,map_mul,show C b*(C z*C r*D.comp M) = C r*D.comp M by
    rw [← mul_assoc,← mul_assoc,ib,one_mul]]
  linear_combination C z*(C r)^4*h

theorem scale_degree (P : R[X]) (r z : R) :
    (C r*P.comp (C z*X)).natDegree ≤ P.natDegree := by
  refine (natDegree_C_mul_le ..).trans (natDegree_comp_le.trans ?_)
  have small : (C z*X).natDegree ≤ 1 := by compute_degree!
  exact (Nat.mul_le_mul_left P.natDegree small).trans (by rw [mul_one])

variable [Fact p.Prime]

/-- The harmonic parameter is ordinary exactly for p congruent to one modulo four. -/
theorem harmonic_hasse (eq : p = 2*s+1) :
    hasse s (-1 : ZMod p) ≠ 0 ↔ Even s := by
  let K := ZMod p
  have form : (X*(X-1)*(X-C (-1:K)))^s =
      X^s * expand K 2 ((X+C (-1:K))^s) := by
    rw [map_pow,map_add,expand_X,expand_C,← mul_pow]
    congr 1
    rw [map_neg,map_one]
    ring
  change ((X*(X-1)*(X-C (-1:K)))^s).coeff (2*s) ≠ 0 ↔ _
  rw [form,two_mul,coeff_X_pow_mul,coeff_expand (by decide : 0 < 2),even_iff_two_dvd,
    coeff_X_add_C_pow]
  by_cases h : 2 ∣ s
  · rw [ite_eq_left h,iff_true_intro h,iff_true]
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [ne_eq,ZMod.natCast_eq_zero_iff,
      (Fact.out : p.Prime).dvd_choose_iff (by omega : s/2 < p) (by omega : s/2 ≤ s)]
    rintro ⟨i,lt,d⟩
    have := Nat.le_of_dvd (by omega) d
    omega
  rw [ite_eq_right h]
  simp [h]

end ArithmeticLine.Legendre.CoverLift
