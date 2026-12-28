import BranchExchange
import PadicSeries

/-!
# One branch parameter at every ordinary harmonic prime

Exchanging the two nonzero roots sends z to its inverse.
Uniqueness makes this an involution of the same lift. As z
reduces to −1 in odd characteristic, it must be −1 itself.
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

local notation "K" => ZMod p
local notation "res" => (toZMod (p := p))
local notation "L" z:max => (X*(X-(1:Polynomial _))*(X-C z))

theorem harmonic_distinct (eq : p = 2*s+1) : (-1:K) ≠ 1 := by
  have two := (Fact.out : p.Prime).two_le
  have nz : (2:K) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
  intro e
  apply nz
  rw [← one_add_one_eq_two]
  linear_combination -e

private theorem inverse_parameter (hs : Even s)
    (x : CoverLift res p s (-1)) (b : Z) (inv : b*x.z = 1) :
    ∃ y : CoverLift res p s (-1), y.z = b := by
  let r := b^p
  let M := C x.z*X
  let A := C r*x.A.comp M
  let D := C (x.z*r)*x.D.comp M
  let T := C ((x.z*r)^2)*x.T.comp M
  have hb : res b = -1 := by
    have h := congrArg res inv
    rw [map_mul,x.section_eq,mul_neg_one,map_one] at h
    exact neg_eq_iff_eq_neg.mp h
  have hr : res r = -1 := by rw [show r = _ from rfl,map_pow,hb,ZMod.pow_card]
  have hd : res (x.z*r) = 1 := by rw [map_mul,hr,x.section_eq,neg_mul_neg,one_mul]
  have prod : C r*(X^p+x.A).comp M = X^p+A := by
    have id : C r*(C x.z)^p = 1 := by
      rw [← map_pow,← map_mul,show r = _ from rfl,← mul_pow,inv,one_pow,map_one]
    rw [add_comp,mul_add,pow_comp,X_comp,show M = _ from rfl,mul_pow,← mul_assoc,id,one_mul]
  refine ⟨⟨A,D,T,b,(scale_degree ..).trans_lt x.num,(scale_degree ..).trans_lt x.den,
    (scale_degree ..).trans x.ord,?_,?_,?_,hb,?_⟩,rfl⟩
  · rw [show A = _ from rfl,Polynomial.map_mul,map_comp,x.lower,zero_comp,mul_zero]
  · rw [show D = _ from rfl,Polynomial.map_mul,Polynomial.map_C,hd,map_one,
      map_comp,x.denominator,one_comp,one_mul]
  · have pull : (L (-1:K)).comp (M.map res) = -(L (-1:K)) := by
      simp only [M,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,x.section_eq,
        mul_comp,sub_comp,X_comp,one_comp,neg_comp,map_neg,map_one]
      ring
    rw [show T = _ from rfl,Polynomial.map_mul,Polynomial.map_C,map_pow,hd,one_pow,map_one,
      one_mul,map_comp,x.ordinate,pow_comp,pull,hs.neg_pow]
  rw [← prod]
  exact exchange_cover x.equation inv r

theorem harmonic_parameter (eq : p = 2*s+1) (x : CoverLift res p s (-1)) :
    x.z = -1 := by
  have no := harmonic_distinct eq
  have nz : (-1:K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have c := padic_classification eq nz no
  have hs := (harmonic_hasse eq).mp (c.1.mp ⟨x⟩)
  have unit : IsUnit x.z := by
    rw [← IsLocalRing.notMem_maximalIdeal,← ker_toZMod,RingHom.mem_ker,x.section_eq]
    exact nz
  obtain ⟨b,inv⟩ := unit.exists_left_inv
  obtain ⟨y,hy⟩ := inverse_parameter hs x b inv
  have same : x.z = b := (congrArg CoverLift.z (c.2.elim x y)).trans hy
  rw [← same] at inv
  have split : (x.z-1)*(x.z+1) = 0 := by linear_combination inv
  have notone : x.z ≠ 1 := fun h => no (by rw [← x.section_eq,h,map_one])
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp split).resolve_left (sub_ne_zero.mpr notone))

end ArithmeticLine.Legendre.CoverLift
