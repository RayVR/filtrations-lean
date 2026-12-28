import HarmonicSolution

/-!
# Integral coefficients for the harmonic map

Clear the rational denominators and minimize the absolute value of
the leading coefficient. No integer greater than one divides all
the coefficients. Both contact conditions descend because their
divisors are monic.
-/
noncomputable section
open Polynomial Finset

namespace ArithmeticLine.Harmonic

private theorem primitive_vector {S : Finset ℕ} {j : ℕ} (hj : j ∈ S)
    {c : ℕ → ℚ} (ne : c j ≠ 0) :
    ∃ (d : ℕ → ℤ) (a : ℚ), a ≠ 0 ∧ (∀ i ∈ S, (d i : ℚ) = a*c i) ∧
      ∀ p : ℕ, 1 < p → ∃ i ∈ S, ¬(p:ℤ) ∣ d i := by
  classical
  let D (n : ℕ) := ∃ (d : ℕ → ℤ) (a : ℚ), a ≠ 0 ∧ (∀ i ∈ S, (d i : ℚ) = a*c i) ∧
    (d j).natAbs = n
  have ex : ∃ n, D n := by
    obtain ⟨b,h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) S c
    have integral (i) (hi : i ∈ S) : ∃ z : ℤ, (z : ℚ) = (b.val:ℚ) * c i := by
      obtain ⟨z,hz⟩ := h i hi
      exact ⟨z,by simpa [Algebra.smul_def] using hz⟩
    choose! d eq using integral
    exact ⟨_,d,(b.val:ℚ),Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.2),eq,rfl⟩
  obtain ⟨d,a,na,eq,size⟩ := Nat.find_spec ex
  refine ⟨d,a,na,eq,fun p hp => ?_⟩
  by_contra! h
  choose! e div using h
  have pos : 0 < (e j).natAbs := by
    have hn := (eq j hj).trans_ne (mul_ne_zero na ne)
    rw [div j hj] at hn
    exact Int.natAbs_pos.mpr (fun z => hn (by simp [z]))
  have pn : (p:ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have smaller : D (e j).natAbs := by
    refine ⟨e,a/p,div_ne_zero na pn,fun i hi => ?_,rfl⟩
    have t := eq i hi
    rw [div i hi,Int.cast_mul,Int.cast_natCast] at t
    field_simp
    linear_combination t
  have le := Nat.find_min' ex smaller
  rw [← size,div j hj,Int.natAbs_mul,Int.natAbs_natCast] at le
  exact (lt_mul_of_one_lt_left pos hp).not_ge le

variable {s k : ℕ}

private theorem scale_fibre {c : ℕ → ℚ} {d : ℕ → ℤ} {a : ℚ}
    (eq : ∀ j ∈ nodes s k, (d j : ℚ) = a*c j) (u : ℤ) :
    (fibre s k d u).map (Int.castRingHom ℚ) = C a * fibre s k c (u : ℚ) := by
  rw [fibre_map,fibre,fibre,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [Function.comp_apply,Int.coe_castRingHom,eq j hj,C_mul_monomial]
  split <;> simp [mul_assoc]

/-- The same integral solution has nonzero reduction at every prime.
It need not retain the original degree at every prime. -/
theorem primitive_harmonic (sep : s < k) (hs : Even s) (hk : Odd k) :
    ∃ d : ℕ → ℤ, ramification s k d (-1) ∧
      ∀ p : ℕ, 1 < p → ∃ i ∈ nodes s k, ¬(p:ℤ) ∣ d i := by
  obtain ⟨c,h,ne⟩ := harmonic_solution sep hs hk
  have top : k+s ∈ nodes s k := mem_union_right _ (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  obtain ⟨d,a,_,eq,prim⟩ := primitive_vector top ne
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine ⟨d,⟨?_,?_⟩,prim⟩
  · have monic : Monic (X - 1 : ℤ[X]) := by simpa using (monic_X_sub_C (1 : ℤ))
    rw [← map_dvd_map _ inj (monic.pow _),scale_fibre eq]
    simpa using h.1.mul_left (C a)
  rw [← map_dvd_map _ inj ((monic_X_sub_C _).pow _),scale_fibre eq]
  simpa using h.2.mul_left (C a)

end ArithmeticLine.Harmonic
