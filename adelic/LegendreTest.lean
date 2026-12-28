import TensorCentralizer
import DegreeFourTest

/-!
# A single rational test for the Legendre differential

Over a domain of characteristic zero a formal map fixing zero
commutes with 4zX(X−1)(X−z)/(X²−z)² if and only if it
scales the Legendre quadratic differential by its slope.
-/
noncomputable section
open PowerSeries

namespace ArithmeticLine.Branch

variable {R : Type} [CommRing R] {n k : ℕ} {a b : R} {F G U H : R⟦X⟧}

variable [IsDomain R] [CharZero R] {z : R}

private theorem zero_series (h : preserves U 1 0 F) (nz : constantCoeff U ≠ 0) : F = 0 := by
  obtain ⟨zero,_,d⟩ := h
  have ne : U ≠ 0 := fun e => nz (by rw [e,map_zero])
  rw [map_zero,zero_mul,zero_mul,pow_one] at d
  have der := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp d).resolve_left (mul_ne_zero X_ne_zero ne))
  ext n
  rw [map_zero]
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff,zero]
  | succ n =>
    have e := coeff_derivative F n
    rw [der,map_zero,eq_comm] at e
    exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)

/-- Commuting with one degree-four map is equivalent to the differential equation. -/
theorem single_test (nz : z ≠ 0) (test : preserves (legendre z) 1 4 G)
    (fixes : constantCoeff F = 0) (slope : constantCoeff (derivative F) = a) :
    subst G F = subst F G ↔ preserves (legendre z) 1 a F := by
  have sep : Function.Injective fun i : ℕ => (4:R)^i := by
    intro i j h
    apply (pow_right_strictMono₀ (by decide : 1 < (4:ℕ))).injective
    change (4:R)^i = (4:R)^j at h
    change (4:ℕ)^i = (4:ℕ)^j
    exact_mod_cast h
  have unit := (legendre_at_zero _).trans_ne nz
  refine ⟨of_commuting test sep fixes slope,fun h => ?_⟩
  by_cases ne : a = 0
  · rw [ne] at h
    rw [zero_series h unit,subst_zero_of_constantCoeff_zero test.1,
      ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' test.1),map_zero]
  exact tensor_commute h test unit ne (by norm_num)

/-- In particular, a nonconstant map critical at the specified branch
cannot commute with the test map. -/
theorem excludes_critical (nz : z ≠ 0) (test : preserves (legendre z) 1 4 G)
    (fixes : constantCoeff F = 0) (critical : constantCoeff (derivative F) = 0)
    (nonzero : F ≠ 0) : subst G F ≠ subst F G := by
  intro same
  exact nonzero (zero_series ((single_test nz test fixes critical).mp same)
    ((legendre_at_zero _).trans_ne nz))

end ArithmeticLine.Branch
