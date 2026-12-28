import FiveCommutator
import FiveLine

/-!
# The common reduction at precision 25

The critical map and the ordinary cover map agree as formal series
modulo 25. This follows from uniqueness in the four-point problem.
-/
noncomputable section
open Polynomial PadicInt

namespace ArithmeticLine.Legendre

open CoverLift

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

local notation "K" => ZMod 5
local notation "B" => ZMod 25
local notation "Z" => ℤ_[5]
local notation "σ" => ZMod.castHom (by decide : 5 ∣ 25) K
local notation "τ" => (toZModPow (p := 5) 2)

private theorem same_line (x : CoverLift σ 5 2 (-1)) :
    ∃ G : B[X], x.D*G = X^5+x.A ∧ (1-5*X^2)*G = X^5-5*X^3 := by
  have nz : (-1:K) ≠ 0 := by decide
  have no : (-1:K) ≠ 1 := by decide
  have dim : 5 = 2*2+1 := rfl
  obtain ⟨G,h,red,bound,c⟩ := x.affine_contacts dim nz no
  obtain ⟨H,d,zero,one,minus⟩ := five_line 1
  obtain ⟨_,size,res⟩ := five_reduction σ d
  have ordinary := x.ordinary_of_square dim nz no
  obtain ⟨_,_,uniq⟩ := (prime_square dim nz no).2 ordinary
  have first := uniq (x.z,G) ⟨x.section_eq,⟨red,bound⟩,c⟩
  have second := uniq (-1,H) ⟨by simp,⟨res,size⟩,zero,one,by simpa using minus⟩
  have equal : G = H := congrArg Prod.snd (first.trans second.symm)
  exact ⟨G,h,by rw [equal]; exact d⟩

theorem five_same_series (x : CoverLift (toZMod (p := 5)) 5 2 (-1))
    {F H : PowerSeries Z}
    (prod : (x.D : PowerSeries Z)*F = (((X^5+x.A) : Z[X]) : PowerSeries Z))
    (line : (1-5*PowerSeries.X^2)*H = PowerSeries.X^5-5*PowerSeries.X^3) :
    PowerSeries.map τ F = PowerSeries.map τ H := by
  let y := x.reduce τ σ (residue_agrees 1)
  obtain ⟨G,p,q⟩ := same_line y
  have unit : IsUnit (y.D : PowerSeries B) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe]
    apply prime_power_unit (p := 5) (m := 2) (by decide) σ
    rw [← coeff_map,y.denominator]
    simp
  have left : PowerSeries.map τ F = (G:PowerSeries B) := by
    apply unit.mul_left_cancel
    rw [← Polynomial.coe_mul,p]
    have e := congrArg (PowerSeries.map τ) prod
    rw [map_mul,← polynomial_map_coe,← polynomial_map_coe,
      Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X] at e
    exact e
  rw [left]
  have u : IsUnit (1-5*PowerSeries.X^2:PowerSeries B) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  apply u.mul_left_cancel
  have right := congrArg (PowerSeries.map τ) line
  simp only [map_mul,map_sub,map_one,map_ofNat,map_pow,PowerSeries.map_X] at right
  rw [right]
  have five : ((5:B[X]) : PowerSeries B) = 5 := by
    rw [← map_ofNat C 5,Polynomial.coe_C,map_ofNat]
  simpa only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_X,
    Polynomial.coe_one,five] using congrArg (fun P : B[X] => (P:PowerSeries B)) q

end ArithmeticLine.Legendre
