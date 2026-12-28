import GaussianPairs
import SquareQuotient

/-!
# Two maps with the same quadratic differential

The first derivative factors into the same three polynomials
as the ordinate. This gives the common tensor equation directly.
-/
noncomputable section
namespace ArithmeticLine.Gaussian

variable {R : Type} [CommRing R] {b : R}

open Polynomial Branch

local notation "U₅" c:max => u5 (C c) ((X:R[X])^2)
local notation "V₅" c:max => v5 (C c) ((X:R[X])^2)
local notation "W₅" c:max => w5 (C c) ((X:R[X])^2)
local notation "U₁₃" c:max => u13 (C c) ((X:R[X])^2)
local notation "V₁₃" c:max => v13 (C c) ((X:R[X])^2)
local notation "W₁₃" c:max => w13 (C c) ((X:R[X])^2)

theorem branch_five (h : b^2 = -2*b-5) :
    ∃ F : PowerSeries R,
      ((V₅ b : R[X]) : PowerSeries R)^2*F = PowerSeries.X*((U₅ b : R[X]) : PowerSeries R)^2 ∧
      preserves (legendre (-1)) 1 (b^2) F := by
  have p : (C b)^2 = -2*C b-5 := by rw [← map_pow,h,map_sub,map_mul,map_neg,map_ofNat,map_ofNat]
  refine on_branch (U := U₅ b) (V := V₅ b) (W := W₅ b) (b := b)
    (by simp [u5]) (by simp [v5]) (fifth p (X^2)) ?_
  simp [u5,v5,w5,derivative_mul]
  ring_nf
  simp only [p]
  ring

theorem branch_thirteen (h : b^2 = 6*b-13) :
    ∃ F : PowerSeries R,
      ((V₁₃ b : R[X]) : PowerSeries R)^2*F = PowerSeries.X*((U₁₃ b : R[X]) : PowerSeries R)^2 ∧
      preserves (legendre (-1)) 1 (b^2) F := by
  have p : (C b)^2 = 6*C b-13 := by rw [← map_pow,h,map_sub,map_mul,map_ofNat,map_ofNat]
  refine on_branch (U := U₁₃ b) (V := V₁₃ b) (W := W₁₃ b) (b := b)
    (by simp [u13]) (by simp [v13]) (thirteenth p (X^2)) ?_
  norm_num [u13,v13,w13,derivative_mul,derivative_pow,map_ofNat]
  ring_nf
  simp only [p]
  ring

end ArithmeticLine.Gaussian
