import GaussianCovers
import GaussianPlaces

/-!
# A common integral realization of two ordinary lifts

There are two commuting rational series over ℤ[i]. At the chosen
places they specialize to the unique normalized cover maps over
ℤ₅ and ℤ₁₃. The comparison uses the actual integral coefficients
before reduction at either prime. In both cases the linear coefficient
rules out descent to the rationals in this coordinate.
-/
noncomputable section
open Polynomial PadicInt

namespace ArithmeticLine.Gaussian

open Legendre Legendre.CoverLift
local notation "O" => GaussianInt

/-- If the slope has a nonzero imaginary part, the linear coefficient
cannot be rational after any specialization to characteristic zero. -/
theorem slope_not_rational {R : Type} [CommRing R] [CharZero R]
    {U F : PowerSeries O} {k : ℕ} {b : O}
    (f : Branch.preserves U k b F) (nonreal : b.im ≠ 0) (ι : O →+* R)
    (m n : ℤ) (nz : m ≠ 0) :
    (m : R) * PowerSeries.coeff 1 (PowerSeries.map ι F) ≠ (n : R) := by
  have inj : Function.Injective ι := by
    obtain ⟨r,rfl⟩ := (Zsqrtd.lift (R := R) (d := -1)).surjective ι
    exact Zsqrtd.lift_injective r (by intro d; nlinarith [sq_nonneg d])
  have slope := f.2.1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative] at slope
  simp only [Nat.cast_zero, zero_add, mul_one] at slope
  rw [PowerSeries.coeff_map, slope]
  intro e
  have h : (m : O)*b = (n : O) := inj (by rw [map_mul, map_intCast, map_intCast, e])
  have c := congrArg Zsqrtd.im h
  simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero] at c
  exact mul_ne_zero nz nonreal c

private theorem specializes {p s : ℕ} [Fact p.Prime] (eq : p = 2*s+1)
    {σ : O →+* ZMod p} (y : CoverLift σ p s (-1)) (hz : y.z = -1)
    (F : PowerSeries O) (prod : (y.D : PowerSeries O)*F =
      ((X^p+y.A : O[X]) : PowerSeries O))
    (ι : O →+* ℤ_[p]) (reduce_at : toZMod.comp ι = σ) :
    ∃ x : CoverLift (toZMod (p := p)) p s (-1), (∀ w, w = x) ∧ x.z = -1 ∧
      (x.D : PowerSeries ℤ_[p])*PowerSeries.map ι F =
        ((X^p+x.A : ℤ_[p][X]) : PowerSeries ℤ_[p]) := by
  let x := y.reduce ι toZMod reduce_at
  have one := (padic_classification eq (neg_ne_zero.mpr one_ne_zero)
    (harmonic_distinct eq)).2
  refine ⟨x,fun w => one.elim w x,?_,?_⟩
  · change ι y.z = -1
    rw [hz,map_neg,map_one]
  have h := congrArg (PowerSeries.map ι) prod
  rw [map_mul,← polynomial_map_coe,← polynomial_map_coe,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_X] at h
  exact h

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Commutativity holds over the Gaussian integers, and each of the
two specializations realizes the whole corresponding p-adic tower. -/
theorem common_integral_model :
    ∃ (F G : PowerSeries O) (ι : O →+* ℤ_[5]) (κ : O →+* ℤ_[13]),
      toZMod.comp ι = atFive ∧ toZMod.comp κ = atThirteen ∧
      PowerSeries.subst G F = PowerSeries.subst F G ∧
      PowerSeries.map atFive F = PowerSeries.X^5 ∧
      PowerSeries.map atThirteen G = PowerSeries.X^13 ∧
      (∀ m n : ℤ, m ≠ 0 → (m : ℤ_[5])*PowerSeries.coeff 1 (PowerSeries.map ι F) ≠ n) ∧
      (∀ m n : ℤ, m ≠ 0 → (m : ℤ_[13])*PowerSeries.coeff 1 (PowerSeries.map κ G) ≠ n) ∧
      (∃ x : CoverLift (toZMod (p := 5)) 5 2 (-1), (∀ w, w = x) ∧ x.z = -1 ∧
        (x.D : PowerSeries ℤ_[5])*PowerSeries.map ι F =
          ((X^5+x.A : ℤ_[5][X]) : PowerSeries ℤ_[5])) ∧
      (∃ y : CoverLift (toZMod (p := 13)) 13 6 (-1), (∀ w, w = y) ∧ y.z = -1 ∧
        (y.D : PowerSeries ℤ_[13])*PowerSeries.map κ G =
          ((X^13+y.A : ℤ_[13][X]) : PowerSeries ℤ_[13])) := by
  obtain ⟨F,G,f,g,fm,gm,rf,rg,comm⟩ := integral_pair
  obtain ⟨ι,li⟩ := lift_residue atFive (by rw [atFive,Zsqrtd.lift_apply_apply]; decide)
  obtain ⟨κ,lk⟩ := lift_residue atThirteen (by rw [atThirteen,Zsqrtd.lift_apply_apply]; decide)
  obtain ⟨x,hx,nx,dx⟩ := cover_five atFive five_relation five_mod
  obtain ⟨y,hy,ny,dy⟩ := cover_thirteen atThirteen thirteen_relation thirteen_mod
  refine ⟨F,G,ι,κ,li,lk,comm,rf,rg,
    slope_not_rational fm (by decide) ι, slope_not_rational gm (by decide) κ,
    specializes (p := 5) (s := 2) rfl x hx F ?_ ι li,
    specializes (p := 13) (s := 6) rfl y hy G ?_ κ lk⟩
  · rw [nx,dx,Polynomial.coe_pow,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    exact f
  rw [ny,dy,Polynomial.coe_pow,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
  exact g

end ArithmeticLine.Gaussian
