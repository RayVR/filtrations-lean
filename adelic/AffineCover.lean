import CoverLift
import NilContact

/-!
# The degree at infinity follows from the cover equation

Across an ideal of square zero the initial error has degree at most
3p. Thus the high coefficients of the denominator vanish. In the
finite chart the quotient becomes a polynomial of degree at most
p+s. No contact at infinity is assumed in this implication.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

variable {S : Type} [CommRing S] {e : R} {u : K} {σ : R →+* K}
  {ρ : S →+* K} {τ : R →+* S}

namespace CoverLift

theorem short_denominator (eq : p = 2*s+1)
    (ideal : ∀ r, σ r = 0 ↔ e ∣ r) (ker : ∀ r, e*r = 0 ↔ σ r = 0) (sq : e^2 = 0)
    (x : CoverLift σ p s u) : x.D.natDegree ≤ s := by
  obtain ⟨B,hB,b⟩ := layer_difference σ σ ideal ker (x.lower.trans (Polynomial.map_zero σ).symm)
  obtain ⟨E,hE,d⟩ := layer_difference σ σ ideal ker (x.denominator.trans (Polynomial.map_one σ).symm)
  have l : x.T.map σ = ((L x.z)^s).map σ := by simp [x.ordinate,x.section_eq]
  obtain ⟨J,hJ,j⟩ := layer_difference σ σ ideal ker l
  rw [zero_add] at hB
  have low : (B.map σ).natDegree < p := b.trans_lt (max_lt x.num (by simp; omega))
  have den : (E.map σ).natDegree < p := d.trans_lt (max_lt x.den (by simp; omega))
  have high : (J.map σ).natDegree ≤ 2*p-2 := by
    refine j.trans (max_le x.ord ?_)
    compute_degree!
    omega
  let W := coverDerivative (X^p) 1 ((L x.z)^s) x.z B E J 0
  have h : coverEquation (X^p) 1 ((L x.z)^s) x.z + C e*W = 0 := by
    have sol := x.equation
    rw [hB,hE,hJ] at sol
    unfold W
    rw [← equation_step sq,mul_zero,add_zero]
    exact sol
  have size : (W.map σ).natDegree ≤ 3*p+s := by
    rw [← layer_degree σ ker,eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h),natDegree_neg]
    unfold coverEquation
    compute_degree!
    omega
  unfold W at size
  rw [variation_map,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one] at size
  simp only [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_one,Polynomial.map_C,x.section_eq,map_zero] at size
  have small := denominator_bound eq low den high size
  rw [hE]
  exact (natDegree_add_le _ _).trans (max_le (by simp) ((layer_degree σ ker _).trans_le small))

/-- On the finite chart, write G = N/D and U = T/D². Both are
polynomials, and the three-section degree bound follows automatically. -/
theorem affine_square (eq : p = 2*s+1)
    (ideal : ∀ r, σ r = 0 ↔ e ∣ r) (ker : ∀ r, e*r = 0 ↔ σ r = 0) (sq : e^2 = 0)
    (x : CoverLift σ p s u) :
    ∃ G U : R[X], x.D * G = X^p+x.A ∧ x.D^2 * U = x.T ∧
      G.natDegree ≤ 3*s+1 ∧ G.map σ = X^p ∧ U.map σ = (L u)^s ∧
      (L x.z).comp G = L x.z * U^2 := by
  obtain ⟨E,hE,_⟩ := layer_difference σ σ ideal ker
    (x.denominator.trans (Polynomial.map_one σ).symm)
  have unit : IsUnit x.D := by
    rw [hE]
    simpa using nil_denominator sq (-E)
  obtain ⟨G,hG⟩ := isUnit_iff_forall_dvd.mp unit (X^p+x.A)
  obtain ⟨U,hU⟩ := isUnit_iff_forall_dvd.mp (unit.pow 2) x.T
  have g := congrArg (Polynomial.map σ) hG
  have t := congrArg (Polynomial.map σ) hU
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    x.lower,x.denominator,add_zero,one_mul] at g
  simp only [Polynomial.map_mul,Polynomial.map_pow,x.ordinate,x.denominator,one_pow,one_mul] at t
  refine ⟨G,U,hG.symm,hU.symm,?_,g.symm,t.symm,?_⟩
  · have inv : (2-x.D)*x.D = 1 := by
      have nil : (C e * E)^2 = 0 := by rw [mul_pow,← map_pow,sq,map_zero,zero_mul]
      rw [hE]
      linear_combination -nil
    have form : G = (2-x.D)*(X^p+x.A) := by rw [hG,← mul_assoc,inv,one_mul]
    have small := short_denominator eq ideal ker sq x
    have low := x.num
    rw [form]
    compute_degree!
    omega
  have h := x.equation
  unfold coverEquation at h
  apply (unit.pow 4).mul_left_cancel
  rw [mul_comp,mul_comp,sub_comp,sub_comp,X_comp,one_comp,C_comp]
  rw [hG,hU] at h
  linear_combination h

end CoverLift
end ArithmeticLine.Legendre
