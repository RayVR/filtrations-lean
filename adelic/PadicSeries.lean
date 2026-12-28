import PadicDifferential
import CoverTensor

/-!
# A common differential forces commutation on the formal branch

At each ordinary parameter the normalized cover gives an integral
p-adic series F. It commutes with every other series that fixes
this branch and scales the same quadratic differential with a
nonzero multiplier. This comparison requires one common base.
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

open ArithmeticLine.Branch

/-- The lifted map exists on the formal branch and belongs to the
commutative family for the lifted Legendre parameter. -/
theorem padic_series (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1)
    (x : CoverLift (toZMod (p := p)) p s a) :
    let c := x.T.coeff (2*p-2)
    ∃ F : PowerSeries Z, (x.D : PowerSeries Z)*F = ((X^p+x.A : Z[X]) : PowerSeries Z) ∧
      c^2 ≠ 0 ∧ preserves (legendre x.z) 1 (c^2) F ∧
      ∀ (G : PowerSeries Z) (b : Z), b ≠ 0 → preserves (legendre x.z) 1 b G →
        PowerSeries.subst G F = PowerSeries.subst F G := by
  have unit : IsUnit (x.D.eval 0) := by
    rw [← IsLocalRing.notMem_maximalIdeal,← ker_toZMod,RingHom.mem_ker,
      ← eval₂_at_apply,← eval_map,x.denominator,eval_one]
    exact one_ne_zero
  have z0 : x.z ≠ 0 := fun h => nz (by rw [← x.section_eq,h,map_zero])
  obtain ⟨zero,slope⟩ := x.padic_value nz no
  obtain ⟨F,prod,h⟩ := series_of_cover unit zero slope (x.padic_differential nz no) x.equation
  have ne := x.padic_nonzero eq nz no
  exact ⟨F,prod,ne,h,fun _ _ nb g =>
    tensor_commute h g ((legendre_at_zero _).trans_ne z0) ne nb⟩

end ArithmeticLine.Legendre.CoverLift
