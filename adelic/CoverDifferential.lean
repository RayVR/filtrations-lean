import CoverWronskian
import CoverRegular

/-!
# A scalar for the invariant differential

The pullback equation for dx/y is N'D−ND' = cT. The proof
uses polynomial identities. It requires neither the group law
nor the theory of canonical lifts.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

namespace CoverLift

variable [Fact p.Prime] {a : ZMod p} {m : ℕ} {σ : ZMod (p^m) →+* ZMod p}

theorem ordinate_nonzero_mod (x : CoverLift σ p s a) : x.T.map σ ≠ 0 := by
  rw [x.ordinate]
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1:ZMod p))) (X_sub_C_ne_zero a))

theorem ordinate_cancel (pos : 0 < m) (x : CoverLift σ p s a)
    {P Q : (ZMod (p^m))[X]} (h : x.T*P = x.T*Q) : P = Q :=
  polynomial_cancel pos σ x.ordinate_nonzero_mod h

theorem numerator_coprime (nz : a ≠ 0) (no : a ≠ 1) (x : CoverLift σ p s a) :
    IsCoprime x.T (partialN (X^p+x.A) x.D x.z) := by
  apply lift_bezout σ
  simp only [x.ordinate,partialN,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Polynomial.map_ofNat,
    x.lower,x.denominator,x.section_eq,add_zero,one_mul,mul_one]
  let P : (ZMod p)[X] := X^p*(X^p-1)+(X^p-C a)*(2*X^p-1)
  have h₀ : IsCoprime X P := by
    have h : IsUnit (P.eval 0) := by
      simp [P,(Fact.out : p.Prime).ne_zero,isUnit_iff_ne_zero,nz]
    simpa using coprime_at h
  have h₁ : IsCoprime (X-1) P := by
    have h : IsUnit (P.eval 1) := by
      apply isUnit_iff_ne_zero.mpr
      simpa [P,show (2:ZMod p)-1 = 1 by ring] using sub_ne_zero.mpr no.symm
    simpa using coprime_at h
  have ha : IsCoprime (X-C a) P := by
    apply coprime_at
    apply isUnit_iff_ne_zero.mpr
    simp [P,ZMod.pow_card,nz,sub_ne_zero.mpr no]
  exact ((h₀.mul_left h₁).mul_left ha).pow_left

theorem source_nontrivial (σ : ZMod (p^m) →+* ZMod p) : Nontrivial (ZMod (p^m)) := by
  refine ⟨0,1,fun e => ?_⟩
  exact zero_ne_one (α := ZMod p) (by simpa using congrArg σ e)

theorem full_numerator (x : CoverLift σ p s a) :
    (X^p+x.A).Monic ∧ (X^p+x.A).natDegree = p := by
  let _ := source_nontrivial σ
  have h : x.A.natDegree < (X^p:(ZMod (p^m))[X]).natDegree := by
    rw [natDegree_X_pow]
    exact x.num
  exact ⟨(monic_X_pow p).add_of_left (degree_lt_degree h),
    (natDegree_add_eq_left_of_natDegree_lt h).trans (natDegree_X_pow _)⟩

/-- There is one multiplier on the differential over the whole base ring. -/
theorem differential (pos : 0 < m) (nz : a ≠ 0) (no : a ≠ 1)
    (x : CoverLift σ p s a) :
    ∃! c : ZMod (p^m), Polynomial.wronskian x.D (X^p+x.A) = C c*x.T := by
  let _ := source_nontrivial σ
  obtain ⟨first,second⟩ := derivative_identities x.equation
  obtain ⟨Q,h⟩ := (x.numerator_coprime nz no).dvd_of_dvd_mul_left ⟨_,first⟩
  rw [h,mul_left_comm] at second
  have same := x.ordinate_cancel pos second
  obtain ⟨mon,deg⟩ := x.full_numerator
  obtain ⟨monD,degD⟩ := denominator_partial mon deg x.den x.z
  have constant : Q.natDegree = 0 := by
    by_cases q : Q = 0
    · rw [q,natDegree_zero]
    have bound := multiplier_bound deg (Fact.out : p.Prime).two_le x.ord x.z
    rw [← same,monD.natDegree_mul' q,degD] at bound
    omega
  obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp constant
  refine ⟨c,by rw [h,mul_comm],fun d hd => ?_⟩
  apply C_injective
  apply x.ordinate_cancel pos
  rw [← h,mul_comm,← hd]

end CoverLift
end ArithmeticLine.Legendre
