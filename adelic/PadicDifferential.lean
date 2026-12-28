import PadicCover

/-!
# The scalar in the p-adic limit

The coefficient at infinity recovers the scalar at every finite
order. It gives the same identity over the p-adic integers.
-/
noncomputable section
open Polynomial PadicInt

namespace ArithmeticLine.Legendre.CoverLift

variable {p s n : ℕ} [Fact p.Prime] {a : ZMod p}

local notation "R" n:max => ZMod (p^(n+1))
local notation "Z" => ℤ_[p]
local notation "pr" i:max => (toZModPow (p := p) (i+1))
local notation "step" i:max =>
  (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (i+1))) (ZMod (p^(i+1))))
local notation "red" i:max =>
  (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero i)) (ZMod p))

/-- The top coefficient of T gives the multiplier of the Wronskian. -/
theorem padic_differential (nz : a ≠ 0) (no : a ≠ 1)
    (x : CoverLift (toZMod (p := p)) p s a) :
    Polynomial.wronskian x.D (X^p+x.A) = C (x.T.coeff (2*p-2))*x.T := by
  apply all_coefficients
  intro i
  let y := x.reduce (pr i) (red i) (residue_agrees i)
  obtain ⟨c,h,_⟩ := y.differential (Nat.succ_pos i) nz no
  rw [← (y.slope_infinity (Nat.succ_pos i) h).1] at h
  rw [wronskian_map,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_mul,
    Polynomial.map_C,← coeff_map]
  exact h

theorem padic_value (nz : a ≠ 0) (no : a ≠ 1)
    (x : CoverLift (toZMod (p := p)) p s a) :
    (X^p+x.A).eval 0 = 0 ∧
    (derivative (X^p+x.A)).eval 0 = (x.T.coeff (2*p-2))^2*x.D.eval 0 := by
  have e (i : ℕ) :
      (pr i) ((X^p+x.A).eval 0) = (pr i) 0 ∧
      (pr i) ((derivative (X^p+x.A)).eval 0) =
        (pr i) ((x.T.coeff (2*p-2))^2*x.D.eval 0) := by
    let y := x.reduce (pr i) (red i) (residue_agrees i)
    obtain ⟨c,h,_⟩ := y.differential (Nat.succ_pos i) nz no
    obtain ⟨v,_,d⟩ := y.finite_slope (Nat.succ_pos i) nz no h 0 (Or.inl rfl)
    rw [zero_mul] at v
    rw [zero_mul,sub_zero,← (y.slope_infinity (Nat.succ_pos i) h).1] at d
    simp only [map_mul,map_pow,← eval₂_at_apply,← eval_map,map_zero,← derivative_map,
      Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,← coeff_map]
    exact ⟨v,d⟩
  exact ⟨all_levels fun i => (e i).1,all_levels fun i => (e i).2⟩

theorem padic_nonzero (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1)
    (x : CoverLift (toZMod (p := p)) p s a) :
    (x.T.coeff (2*p-2))^2 ≠ 0 := by
  let y := x.reduce (pr 2) (red 2) (residue_agrees 2)
  obtain ⟨c,h,_⟩ := y.differential (by decide) nz no
  have ne := y.square_nonzero eq nz no (by decide) h
  rw [← (y.slope_infinity (by decide) h).1] at ne
  intro zero
  exact ne (by change ((x.T.map (pr 2)).coeff (2*p-2))^2 = 0
               rw [coeff_map,← map_pow,zero,map_zero])

end ArithmeticLine.Legendre.CoverLift
