import HarmonicSolution

/-!
# Harmonic lifts at finite order

Work at a maximal ideal of residue characteristic zero. When the
residue of u is -1, the ramification equations have a solution
nonzero in the residue field modulo M^n exactly when u = -1 modulo
M^n. This holds for all n > 0 and all the odd orders with k > s.
The identity map is excluded.
-/

noncomputable section
open Finset

namespace ArithmeticLine.Harmonic

variable {R : Type} [CommRing R] {M : Ideal R}
variable {s k n : ℕ}

/-- A coefficient with nonzero residue is a unit at every finite order. -/
private theorem unit_of_residue (mx : M.IsMaximal) (hn : n ≠ 0)
    {b : R ⧸ M^n} (nz : Ideal.Quotient.factor (Ideal.pow_le_self hn : M^n ≤ M) b ≠ 0) :
    IsUnit b := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.factor_mk,Ne,Ideal.Quotient.eq_zero_iff_mem] at nz
  obtain ⟨a,y,my,eq⟩ := mx.exists_inv nz
  let π := Ideal.Quotient.mk (M^n)
  have nil : IsNilpotent (π y) :=
    ⟨n,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow my n)⟩
  have h : π a * π z = 1 - π y := by
    rw [← map_mul,eq_sub_iff_add_eq.mpr eq,map_sub,map_one]
  exact isUnit_of_mul_isUnit_right (h.symm ▸ nil.isUnit_one_sub)

/-- The quotient by M^n receives the rational numbers since every
nonzero integer has invertible image. -/
private def rationals (mx : M.IsMaximal) [CharZero (R ⧸ M)] (hn : n ≠ 0) :
    ℚ →+* R ⧸ M^n :=
  IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom (R ⧸ M^n)) fun y =>
    unit_of_residue mx hn (by
      rw [Int.coe_castRingHom,map_intCast]
      exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero y.2))

/-- Solvability to order n is equivalent to the harmonic congruence.
Coefficients may vary with n. -/
theorem lift_iff (mx : M.IsMaximal) [CharZero (R ⧸ M)] (hn : n ≠ 0)
    {u : R} (res : u+1 ∈ M)
    (sep : s < k) (hs : Even s) (hk : Odd k) (degree : 1 < k+s) :
    (∃ c : ℕ → R ⧸ M^n, ramification s k c (Ideal.Quotient.mk (M^n) u) ∧
      ∃ j ∈ nodes s k, Ideal.Quotient.factor (Ideal.pow_le_self hn : M^n ≤ M) (c j) ≠ 0) ↔
      u+1 ∈ M^n := by
  let : Field (R ⧸ M) := Ideal.Quotient.field _
  let σ := Ideal.Quotient.factor (Ideal.pow_le_self hn : M^n ≤ M)
  have e : σ (Ideal.Quotient.mk (M^n) u) = -1 := by
    rw [eq_neg_iff_add_eq_zero,show σ = _ from rfl,Ideal.Quotient.factor_mk,
      ← (Ideal.Quotient.mk M).map_one,← map_add,Ideal.Quotient.eq_zero_iff_mem]
    exact res
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_add,map_one]
  constructor
  · rintro ⟨c,h,nz⟩
    obtain ⟨b,nb,eq⟩ := h.rigid sep hs hk degree σ e nz
    exact (unit_of_residue mx hn nb).mul_left_cancel (eq.trans (mul_zero _).symm)
  intro hu
  let f := rationals mx hn
  obtain ⟨c,h,ne⟩ := harmonic_solution sep hs hk
  refine ⟨f ∘ c,?_,k+s,mem_union_right _ (mem_Icc.mpr ⟨by omega,le_rfl⟩),?_⟩
  · rw [eq_neg_iff_add_eq_zero.mpr hu]
    simpa only [map_neg,map_one] using h.map f
  exact (map_ne_zero_iff (σ.comp f) (σ.comp f).injective).mpr ne

end ArithmeticLine.Harmonic
