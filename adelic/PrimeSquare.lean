import MixedLift
import DualFixed

/-!
# Two lifts of the same four marked points

At order s+1 in characteristic p = 2s+1 the Hasse invariant
controls two different problems. Over the dual numbers a
nonzero displacement is possible exactly when the invariant
vanishes. Modulo p² a lift exists exactly when it does not
vanish. Then both the fourth point and the affine map are unique.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {p s : ℕ} [Fact p.Prime]

theorem residue (σ : ZMod (p^2) →+* ZMod p) :
    (∀ x, (p:ZMod (p^2))*x = 0 ↔ σ x = 0) ∧
    (∀ x, σ x = 0 → (p:ZMod (p^2)) ∣ x) := by
  have hp := (Fact.out : p.Prime).pos
  constructor
  · intro x
    rw [← ZMod.natCast_zmod_val x,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
      map_natCast,ZMod.natCast_eq_zero_iff]
    conv_lhs => lhs; rw [sq]
    exact mul_dvd_mul_iff_left hp.ne'
  intro x
  rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff]
  exact fun h => map_dvd (Nat.castRingHom (ZMod (p^2))) h

/-- An affine map G reduces to X^p. The degree bound is the condition
at infinity. Both G and the fourth fixed point are allowed to vary. -/
theorem prime_square (eq : p = 2*s+1) {u : ZMod p} (nz : u ≠ 0) (no : u ≠ 1) :
    let σ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    let solution (pair : ZMod (p^2) × (ZMod (p^2))[X]) :=
      σ pair.1 = u ∧
      (pair.2.map σ = X^p ∧ pair.2.natDegree ≤ 3*s+1) ∧
      X^(s+1) ∣ pair.2 ∧ (X-1)^(s+1) ∣ pair.2-1 ∧
      (X-C pair.1)^(s+1) ∣ pair.2-C pair.1
    ((∃ pair, solution pair) ↔ hasse s u ≠ 0) ∧
      (hasse s u ≠ 0 → ∃! pair, solution pair) := by
  intro σ
  obtain ⟨ker,res⟩ := residue σ
  have units (j : ℕ) (pos : 0 < j) (le : j ≤ s) : IsUnit (j:ZMod (p^2)) := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff (by decide),Nat.coprime_comm,
      (Fact.out : p.Prime).coprime_iff_not_dvd]
    exact fun h => (Nat.le_of_dvd pos h).not_gt (by omega)
  exact mixed_lift eq nz no (ZMod.pow_card u) σ (ZMod.ringHom_surjective σ) ker res units

end ArithmeticLine.Legendre
