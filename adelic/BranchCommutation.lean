import BranchDifference

/-!
# Commutation under a common differential

In characteristic zero, the linear term determines the whole
map. In positive characteristic the same proof determines all
orders before the first n for which (k+1)n+1 vanishes.
-/
noncomputable section
open PowerSeries

namespace ArithmeticLine.Branch

variable {R : Type} [CommRing R] {n k : ℕ} {a b : R} {F G U H : R⟦X⟧}

variable [IsDomain R]

/-- The maps agree through degree m if none of the first m
coefficient equations loses its linear term. -/
theorem agree_through (left : preserves U k a F) (right : preserves U k a G)
    (unit : constantCoeff U ≠ 0) (nz : a ≠ 0)
    (m : ℕ) (good : ∀ j : ℕ, j < m → (k+1:R)*j+1 ≠ 0) :
    X^(m+1) ∣ F-G := by
  obtain ⟨f,rfl⟩ := X_dvd_iff.mpr left.1
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr right.1
  have dv (i : ℕ) (le : i ≤ m) : X^i ∣ f-g := by
    induction i with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ i ih =>
      obtain ⟨H,h⟩ := ih (by omega)
      have e := first_difference left right h
      have z := (mul_eq_zero.mp e).resolve_left
        (mul_ne_zero (mul_ne_zero unit (pow_ne_zero _ nz)) (good i le))
      rw [h,pow_succ]
      exact mul_dvd_mul (dvd_refl _) (X_dvd_iff.mpr z)
  rw [← mul_sub,pow_succ']
  exact mul_dvd_mul (dvd_refl _) (dv m le_rfl)

/-- Equality of multipliers implies equality of series. -/
theorem multiplier_unique [CharZero R] (left : preserves U k a F)
    (right : preserves U k a G) (unit : constantCoeff U ≠ 0) (nz : a ≠ 0) : F = G := by
  apply sub_eq_zero.mp
  ext i
  rw [map_zero]
  have nonzero (j : ℕ) (_ : j < i) : (k+1:R)*j+1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero ((k+1)*j))
  exact X_pow_dvd_iff.mp (agree_through left right unit nz i nonzero) i (by omega)

/-- The chain rule and uniqueness give commutation without a group law. -/
theorem tensor_commute [CharZero R] (left : preserves U k a F) (right : preserves U k b G)
    (unit : constantCoeff U ≠ 0) (na : a ≠ 0) (nb : b ≠ 0) :
    subst G F = subst F G := by
  have r := right.comp left
  rw [mul_comm b a] at r
  exact multiplier_unique (left.comp right) r unit (mul_ne_zero na nb)

/-- At weight two and p = 2s+1, the commutator vanishes through
degree s. The first possible discrepancy has degree s+1. -/
theorem quadratic_commute {p s : ℕ} [CharP R p] (eq : p = 2*s+1)
    (left : preserves U 1 a F) (right : preserves U 1 b G)
    (unit : constantCoeff U ≠ 0) (na : a ≠ 0) (nb : b ≠ 0) :
    X^(s+1) ∣ (subst G F-subst F G : R⟦X⟧) := by
  have r := right.comp left
  rw [mul_comm b a] at r
  apply agree_through (left.comp right) r unit (mul_ne_zero na nb)
  intro j hj
  have size : 2*j+1 < p := by omega
  have ne : ((2*j+1:ℕ) : R) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff R p]
    exact fun d => size.not_ge (Nat.le_of_dvd (by omega) d)
  simpa only [Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,one_add_one_eq_two] using ne

end ArithmeticLine.Branch
