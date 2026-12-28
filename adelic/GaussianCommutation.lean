import GaussianDifferential
import GaussianResidues

/-!
# Commuting lifts at five and thirteen in one integral ring

Both formal series have coefficients in ℤ[i]. The two reduction
maps are defined on that ring. Commutation holds before either
reduction, by the common Legendre differential.
-/
noncomputable section
namespace ArithmeticLine.Gaussian

variable {R : Type} [CommRing R] {b : R}

open Polynomial Branch
local notation "O" => GaussianInt

theorem integral_pair :
    ∃ F G : PowerSeries O,
      ((v5 (C five) (X^2) : O[X]) : PowerSeries O)^2*F =
        PowerSeries.X*((u5 (C five) (X^2) : O[X]) : PowerSeries O)^2 ∧
      ((v13 (C thirteen) (X^2) : O[X]) : PowerSeries O)^2*G =
        PowerSeries.X*((u13 (C thirteen) (X^2) : O[X]) : PowerSeries O)^2 ∧
      preserves (legendre (-1)) 1 (five^2) F ∧
      preserves (legendre (-1)) 1 (thirteen^2) G ∧
      PowerSeries.map atFive F = PowerSeries.X^5 ∧
      PowerSeries.map atThirteen G = PowerSeries.X^13 ∧
      PowerSeries.subst G F = PowerSeries.subst F G := by
  obtain ⟨F,f,fm⟩ := branch_five five_relation
  obtain ⟨G,g,gm⟩ := branch_thirteen thirteen_relation
  have nf : five ≠ 0 := by
    intro h
    have d := five_relation
    rw [h] at d
    norm_num at d
  have ng : thirteen ≠ 0 := by
    intro h
    have d := thirteen_relation
    rw [h] at d
    norm_num at d
  exact ⟨F,G,f,g,fm,gm,reduction_five f,reduction_thirteen g,
    tensor_commute fm gm ((legendre_at_zero _).trans_ne (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ nf) (pow_ne_zero _ ng)⟩

end ArithmeticLine.Gaussian
