import GaussianPairs

/-!
# Two different residue maps on one coefficient ring

The root i goes to 3 at five and to 5 at thirteen. The
denominators in the two charts have constant coefficient one.
Their images at the respective primes are the constant series one.
-/
noncomputable section
namespace ArithmeticLine.Gaussian

variable {R : Type} [CommRing R] {b : R}

open Polynomial

local notation "O" => GaussianInt

def five : O := -1+2*Zsqrtd.sqrtd
def thirteen : O := 3+2*Zsqrtd.sqrtd

def atFive : O →+* ZMod 5 := Zsqrtd.lift ⟨3,by decide⟩
def atThirteen : O →+* ZMod 13 := Zsqrtd.lift ⟨5,by decide⟩

theorem five_relation : five^2 = -2*five-5 := by
  have sq : (Zsqrtd.sqrtd:O)^2 = -1 := by rw [pow_two,Zsqrtd.dmuld]; norm_num
  unfold five
  linear_combination 4*sq

theorem thirteen_relation : thirteen^2 = 6*thirteen-13 := by
  have h : thirteen = five+4 := by unfold thirteen five; ring
  rw [h]
  linear_combination five_relation

theorem five_mod : atFive five = 0 := by
  rw [atFive,Zsqrtd.lift_apply_apply]
  decide

theorem thirteen_mod : atThirteen thirteen = 0 := by
  rw [atThirteen,Zsqrtd.lift_apply_apply]
  decide

theorem reduction_five {F : PowerSeries O}
    (prod : ((v5 (C five) (X^2) : O[X]) : PowerSeries O)^2*F =
      PowerSeries.X*((u5 (C five) (X^2) : O[X]) : PowerSeries O)^2) :
    PowerSeries.map atFive F = PowerSeries.X^5 := by
  have e := congrArg (PowerSeries.map atFive) prod
  rw [map_mul,map_pow,← polynomial_map_coe,map_mul,PowerSeries.map_X,map_pow,
    ← polynomial_map_coe] at e
  simp only [u5,v5,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,five_mod,map_zero,
    zero_mul,add_zero,Polynomial.coe_one,one_pow,one_mul,
    Polynomial.coe_pow,Polynomial.coe_X] at e
  rw [e]
  ring

theorem reduction_thirteen {G : PowerSeries O}
    (prod : ((v13 (C thirteen) (X^2) : O[X]) : PowerSeries O)^2*G =
      PowerSeries.X*((u13 (C thirteen) (X^2) : O[X]) : PowerSeries O)^2) :
    PowerSeries.map atThirteen G = PowerSeries.X^13 := by
  have e := congrArg (PowerSeries.map atThirteen) prod
  rw [map_mul,map_pow,← polynomial_map_coe,map_mul,PowerSeries.map_X,map_pow,
    ← polynomial_map_coe] at e
  have p : (13:(ZMod 13)[X]) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg C (by decide : (13:ZMod 13) = 0)
  have pp : (26:(ZMod 13)[X]) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg C (by decide : (26:ZMod 13) = 0)
  simp only [u13,v13,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Polynomial.map_sub,
    Polynomial.map_ofNat,p,pp,thirteen_mod,map_zero,mul_zero,zero_mul,sub_zero,
    add_zero,Polynomial.coe_one,one_pow,one_mul,Polynomial.coe_pow,Polynomial.coe_X] at e
  rw [e]
  ring

end ArithmeticLine.Gaussian
