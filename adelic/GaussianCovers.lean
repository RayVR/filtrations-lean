import GaussianCommutation
import HarmonicParameter

/-!
# The two integral maps solve the normalized cover equation

The square factors give degree bounds and the required residue
of the ordinate. These statements apply both over the Gaussian
integers and over a compatible p-adic ring.
-/
noncomputable section
namespace ArithmeticLine.Gaussian

variable {R : Type} [CommRing R] {b : R}

open Polynomial Legendre

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem cover_five (σ : R →+* ZMod 5) (h : b^2 = -2*b-5) (red : σ b = 0) :
    ∃ x : CoverLift σ 5 2 (-1), x.z = -1 ∧
      X^5+x.A = X*(u5 (C b) (X^2))^2 ∧ x.D = (v5 (C b) (X^2))^2 := by
  let U : R[X] := u5 (C b) (X^2)
  let V : R[X] := v5 (C b) (X^2)
  let W : R[X] := w5 (C b) (X^2)
  let A := X*(2*X^2*C b+(C b)^2)
  have id : X^5+A = X*U^2 := by unfold A U u5; ring
  have p : (C b)^2 = -2*C b-5 := by rw [← map_pow,h,map_sub,map_mul,map_neg,map_ofNat,map_ofNat]
  refine ⟨⟨A,V^2,U*V*W,-1,?_,?_,?_,?_,?_,?_,by simp,?_⟩,rfl,id,rfl⟩
  · unfold A; compute_degree!
  · unfold V v5; compute_degree!
  · unfold U V W u5 v5 w5; compute_degree!
  · simp [A,red]
  · simp [V,v5,red]
  · simp [U,V,W,u5,v5,w5,red]
    ring
  rw [id]
  exact lift_identity (fifth p (X^2))

private theorem small_constants :
    (13:(ZMod 13)[X]) = 0 ∧ (26:(ZMod 13)[X]) = 0 := by
  constructor
  · simpa only [map_ofNat,map_zero] using congrArg C (by decide : (13:ZMod 13) = 0)
  simpa only [map_ofNat,map_zero] using congrArg C (by decide : (26:ZMod 13) = 0)

private theorem last_factor (σ : R →+* ZMod 13) (red : σ b = 0) :
    (w13 (C b) (X^2)).map σ = ((X:(ZMod 13)[X])^2-1)^6 := by
  have p := small_constants.1
  simp only [w13,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_pow,Polynomial.map_ofNat,Polynomial.map_X,
    Polynomial.map_C,red,map_zero,mul_zero,sub_zero,zero_sub]
  linear_combination (8*(X^10+X^2)-16*(X^8+X^4)+16*X^6)*p

theorem cover_thirteen (σ : R →+* ZMod 13) (h : b^2 = 6*b-13) (red : σ b = 0) :
    ∃ x : CoverLift σ 13 6 (-1), x.z = -1 ∧
      X^13+x.A = X*(u13 (C b) (X^2))^2 ∧ x.D = (v13 (C b) (X^2))^2 := by
  let U : R[X] := u13 (C b) (X^2)
  let V : R[X] := v13 (C b) (X^2)
  let W : R[X] := w13 (C b) (X^2)
  let J := (5*C b-26)*X^4+(13-2*C b)*X^2+C b
  let A := X*(2*X^6*J+J^2)
  have id : X^13+A = X*U^2 := by unfold A J U u13; ring
  have p : (C b)^2 = 6*C b-13 := by rw [← map_pow,h,map_sub,map_mul,map_ofNat,map_ofNat]
  obtain ⟨q,t⟩ := small_constants
  have vm : V.map σ = 1 := by simp [V,v13,red,q,t]
  refine ⟨⟨A,V^2,U*V*W,-1,?_,?_,?_,?_,?_,?_,by simp,?_⟩,rfl,id,rfl⟩
  · unfold A J; compute_degree!
  · unfold V v13; compute_degree!
  · unfold U V W u13 v13 w13; compute_degree!
  · simp [A,J,red,q,t]
  · rw [Polynomial.map_pow,vm,one_pow]
  · rw [Polynomial.map_mul,Polynomial.map_mul,vm,show W.map σ = _ from last_factor σ red]
    simp [U,u13,red,q,t]
    ring
  rw [id]
  exact lift_identity (thirteenth p (X^2))

end ArithmeticLine.Gaussian
