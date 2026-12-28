import CoverDifferential

/-!
# The slope in the chart at infinity

For a monic numerator of degree p, the derivative in the reciprocal
coordinate is the coefficient of degree p−1 in D. The top coefficients
of the two differential identities determine it exactly.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

namespace CoverLift

private theorem top_derivative {i : ℕ} (pos : 0 < i) (P : R[X]) :
    (derivative P).coeff (i-1) = P.coeff i * i := by
  rw [coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]

private theorem top_two {P Q : R[X]} {i j k : ℕ}
    (u : P.natDegree ≤ i) (v : Q.natDegree ≤ j) (eq : k = i+j) :
    (P*Q).coeff k = P.coeff i*Q.coeff j := by
  rw [eq,coeff_mul_add_eq_of_natDegree_le u v]

private theorem top_three {P Q E : R[X]} {i j l k : ℕ}
    (u : P.natDegree ≤ i) (v : Q.natDegree ≤ j) (w : E.natDegree ≤ l) (eq : k = i+j+l) :
    (P*Q*E).coeff k = P.coeff i*Q.coeff j*E.coeff l := by
  have uv : (P*Q).natDegree ≤ i+j := natDegree_mul_le.trans (Nat.add_le_add u v)
  rw [top_two uv w eq,coeff_mul_add_eq_of_natDegree_le u v]

private theorem top_monic {P : R[X]} {k : ℕ} (mon : P.Monic) (deg : P.natDegree = k) :
    P.coeff k = 1 := by
  rw [← deg,coeff_natDegree,mon.leadingCoeff]

private theorem ordinate_top [Nontrivial R] {N D T : R[X]} {z c : R} (hp : 2 ≤ p)
    (mon : N.Monic) (deg : N.natDegree = p) (den : D.natDegree < p)
    (ord : T.natDegree ≤ 2*p-2)
    (id : partialD N D z*C c =
      4*derivative N*L z*T-N*(derivative (L z)*T+2*L z*derivative T)) :
    T.coeff (2*p-2) = c := by
  obtain ⟨monD,degD⟩ := denominator_partial mon deg den z
  have ln : (L z).natDegree ≤ 3 := by compute_degree!
  have nd : (derivative N).natDegree ≤ p-1 := by rw [← deg]; exact natDegree_derivative_le N
  have ld : (derivative (L z)).natDegree ≤ 3-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right ln _)
  have td : (derivative T).natDegree ≤ (2*p-2)-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right ord _)
  have lc : (L z).coeff 3 = 1 := by
    have h : L z = X^3-C (1+z)*X^2+C z*X := by rw [map_add,map_one]; ring
    rw [h,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul]
    norm_num [coeff_X_pow,coeff_X]
  have rearranged : C c*partialD N D z =
      C (4:R)*(derivative N*L z*T) - (N*derivative (L z)*T) -
        C (2:R)*(N*L z*derivative T) := by
    rw [mul_comm,id,map_ofNat,map_ofNat]
    ring
  have h := congrArg (fun P : R[X] => P.coeff (3*p)) rearranged
  rw [coeff_C_mul,top_monic monD degD,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,
    top_three nd ln ord (by omega),top_three deg.le ld ord (by omega),
    top_three deg.le ln td (by omega),top_derivative (by omega : 0 < p),
    top_derivative (by decide : 0 < 3),top_derivative (by omega : 0 < 2*p-2),
    top_monic mon deg,lc,Nat.cast_sub (by omega : 2 ≤ 2*p)] at h
  push_cast at h
  linear_combination -h

variable [Fact p.Prime] {a : ZMod p} {m : ℕ} {σ : ZMod (p^m) →+* ZMod p}

theorem slope_infinity (pos : 0 < m) (x : CoverLift σ p s a)
    {c : ZMod (p^m)} (h : Polynomial.wronskian x.D (X^p+x.A) = C c*x.T) :
    x.T.coeff (2*p-2) = c ∧ x.D.coeff (p-1) = c^2 := by
  let _ := source_nontrivial σ
  obtain ⟨mon,deg⟩ := x.full_numerator
  have hp := (Fact.out : p.Prime).two_le
  have id := (derivative_identities x.equation).2
  rw [h,← mul_assoc,mul_comm _ x.T] at id
  have tc := ordinate_top hp mon deg x.den x.ord (x.ordinate_cancel pos id)
  refine ⟨tc,?_⟩
  have w := congrArg (fun P : (ZMod (p^m))[X] => P.coeff (2*p-2)) h
  rw [quotient_numerator] at w
  have d : x.D.natDegree ≤ p-1 := Nat.le_sub_one_of_lt x.den
  have dn : (derivative (X^p+x.A)).natDegree ≤ p-1 := by
    exact (natDegree_derivative_le _).trans (Nat.sub_le_sub_right deg.le _)
  have dd : (derivative x.D).natDegree ≤ p-1-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right d _)
  rw [coeff_sub,coeff_C_mul,tc,top_two dn d (by omega),top_two deg.le dd (by omega),
    top_derivative (by omega : 0 < p),top_derivative (by omega : 0 < p-1),
    top_monic mon deg,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at w
  linear_combination w

end CoverLift
end ArithmeticLine.Legendre
