import CoverDifferential

/-!
# First coefficient of the multiplier

The reduction of the differential equation after division by p
determines the multiplier modulo p². Its square is nonzero at
every order from p³ onwards.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

namespace CoverLift

variable [Fact p.Prime] {a : ZMod p} {m : ℕ} {σ : ZMod (p^m) →+* ZMod p}

local notation "R₂" => ZMod (p^2)
local notation "R₃" => ZMod (p^3)

theorem differential_reduce {k : ℕ} (τ : ZMod (p^m) →+* ZMod (p^k))
    (ρ : ZMod (p^k) →+* ZMod p) (agree : ρ.comp τ = σ)
    (x : CoverLift σ p s a) {c : ZMod (p^m)}
    (h : Polynomial.wronskian x.D (X^p+x.A) = C c*x.T) :
    let y := x.reduce τ ρ agree
    Polynomial.wronskian y.D (X^p+y.A) = C (τ c)*y.T := by
  simpa only [wronskian_map,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_X,
    Polynomial.map_pow,Polynomial.map_C,reduce] using congrArg (Polynomial.map τ) h

/-- The multiplier is p times any lift of the inverse Hasse invariant. -/
theorem multiplier_square (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1)
    {σ : R₂ →+* ZMod p} (x : CoverLift σ p s a) {c : R₂}
    (h : Polynomial.wronskian x.D (X^p+x.A) = C c*x.T) (b : R₂) (lift : σ b = (hasse s a)⁻¹) :
    c = (p:R₂)*b := by
  obtain ⟨ker,res⟩ := residue σ
  obtain ⟨G,prod,red,bound,contacts⟩ := x.affine_contacts eq nz no
  obtain ⟨Q,small,shape⟩ := (residue_correction eq σ ker res G).mp ⟨red,bound⟩
  have units (j : ℕ) (pos : 0 < j) (le : j ≤ s) : IsUnit (j:R₂) := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff (by decide),Nat.coprime_comm,
      (Fact.out : p.Prime).coprime_iff_not_dvd]
    exact fun d => (Nat.le_of_dvd pos d).not_gt (by omega)
  rw [shape] at contacts
  obtain ⟨_,_,_,diff,_⟩ := (mixed_contacts eq nz no σ ker units x.section_eq Q small).mp contacts
  have w : Polynomial.wronskian x.D (X^p+x.A) = C (p:R₂)*(x.D^2*(X^(p-1)+derivative Q)) := by
    rw [← prod,shape,quotient_numerator,derivative_mul,derivative_add,derivative_pow,derivative_X,
      derivative_mul,derivative_C]
    ring
  have e : (x.D^2*(X^(p-1)+derivative Q)).map σ = (C b*x.T).map σ := by
    rw [Polynomial.map_mul,Polynomial.map_pow,x.denominator,one_pow,one_mul,
      Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,← derivative_map,
      Polynomial.map_mul,Polynomial.map_C,x.ordinate,lift,diff]
  apply C_injective
  apply x.ordinate_cancel (by decide)
  rw [mul_comm,← h,w,correction_eq σ ker e,map_mul]
  ring

theorem multiplier_ne_zero (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1)
    {σ : R₂ →+* ZMod p} (x : CoverLift σ p s a) {c : R₂}
    (h : Polynomial.wronskian x.D (X^p+x.A) = C c*x.T) : c ≠ 0 := by
  obtain ⟨b,lift⟩ := ZMod.ringHom_surjective σ (hasse s a)⁻¹
  rw [x.multiplier_square eq nz no h b lift,ne_eq,(residue σ).1 b,lift,inv_eq_zero]
  exact x.ordinary_of_square eq nz no

/-- The square of the multiplier never vanishes from the third order on. -/
theorem square_nonzero (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1) (large : 3 ≤ m)
    (x : CoverLift σ p s a) {c : ZMod (p^m)}
    (h : Polynomial.wronskian x.D (X^p+x.A) = C c*x.T) : c^2 ≠ 0 := by
  let θ := ZMod.castHom (pow_dvd_pow p large) R₃
  let τ := ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) R₂
  let ρ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have agree : ρ.comp (τ.comp θ) = σ := Subsingleton.elim _ _
  have d := x.differential_reduce (τ.comp θ) ρ agree h
  intro zero
  apply multiplier_ne_zero eq nz no (x.reduce (τ.comp θ) ρ agree) d
  exact square_zero_descends τ (θ c) (by rw [← map_pow,zero,map_zero])

end CoverLift
end ArithmeticLine.Legendre
