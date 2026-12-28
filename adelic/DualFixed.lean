import DualContact
import NormalizedPair

/-!
# Moving a fourth fixed point over the dual numbers

Start from Frobenius on the line and fix the marked sections 0, 1
and infinity. Prescribe order s+1 at all four sections where
p = 2s+1. In the affine chart take N = X^p + εA and D = 1 − εB.
The degree bound on B gives order s+1 at infinity. A normalization
fixes the leading coefficient of N.
-/
noncomputable section
open Polynomial TrivSqZeroExt DualNumber

namespace ArithmeticLine.Legendre

variable {K : Type} [Field K] {p n s : ℕ}
local notation "ι" => algebraMap K (DualNumber K)
local notation "π" => AlgHom.toRingHom (TrivSqZeroExt.fstHom K K K)
local notation "E" => C (ε : DualNumber K)

variable [Fact p.Prime] [CharP K p] {u : K}

local notation "num" p:max A:max => (X^p + E * Polynomial.map ι A)
local notation "den" B:max => (1 - E * Polynomial.map ι B)

private theorem contacts (eq : p = 2*s+1) (fixed : u^p = u) (v : K) (A B : K[X]) :
    let z := ι u + ε * ι v
    let H := A + X^p * B
    (X^(s+1) ∣ num p A ∧ (X-1)^(s+1) ∣ num p A - den B ∧
      (X-C z)^(s+1) ∣ num p A - C z * den B) ↔
    (X^(s+1) ∣ H ∧ (X-1)^(s+1) ∣ H ∧ (X-C u)^(s+1) ∣ H - C v) := by
  have le : s+1 ≤ p := by omega
  have pn : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro z H
  have zero := dual_contact le (0 : K[ε]) (0:K) A B
  have one := dual_contact le (1 : K[ε]) (0:K) A B
  have other := dual_contact le z v A B
  have f : z.fst = u := by simp [z,algebraMap_eq_inl]
  have e : z^p + ε * ι v = z := by rw [show z = ι u + ε * ι v from rfl,dual_power,fixed]
  rw [e,f] at other
  simp only [zero_pow pn,map_zero,mul_zero,add_zero,zero_mul,sub_zero,fst_zero] at zero
  simp only [one_pow,map_zero,mul_zero,add_zero,map_one,one_mul,sub_zero,fst_one] at one
  erw [sub_zero,sub_zero] at zero
  exact and_congr zero (and_congr one other)

/-- A first-order motion of the normalized fourth point exists exactly
when its displacement annihilates the Hasse invariant. The coefficients
of the rational map can vary with the motion. -/
theorem dual_fixed_iff (eq : p = 2*s+1) (nz : u ≠ 0) (no : u ≠ 1) (fixed : u^p = u) (v : K) :
    let z := ι u + ε * ι v
    (∃ A B : K[X], A.natDegree < p ∧ B.natDegree ≤ s ∧
      X^(s+1) ∣ num p A ∧ (X-1)^(s+1) ∣ num p A - den B ∧
      (X-C z)^(s+1) ∣ num p A - C z * den B) ↔ v * hasse s u = 0 := by
  intro z
  rw [← tangent_iff eq nz no v]
  constructor
  · rintro ⟨A,B,a,b,h⟩
    exact ⟨_,correction_bound eq a b,(contacts eq fixed v A B).mp h⟩
  rintro ⟨H,bound,h⟩
  obtain ⟨A,B,a,b,rfl⟩ := split_correction eq bound
  exact ⟨A,B,a,b,(contacts eq fixed v A B).mpr h⟩

end ArithmeticLine.Legendre
