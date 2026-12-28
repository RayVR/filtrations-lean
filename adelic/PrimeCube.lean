import Ordinate

/-!
# The third order separates the two lift problems

Modulo p² the three finite contacts are equivalent to the
existence of a compatible ordinate for the Legendre double cover.
Modulo p³ the same ordinate equation precludes even order two at
zero, provided the reduction modulo p² has the degree bound at
infinity. This does not rule out a lift of the curve itself.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}

local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

variable [Fact p.Prime]

local notation "R₂" => ZMod (p^2)
local notation "R₃" => ZMod (p^3)

/-- A normalized lift has a compatible ordinate on the affine curve if
and only if it satisfies the three finite contacts modulo p². -/
theorem cover_iff (eq : p = 2*s+1) (σ : R₂ →+* ZMod p)
    {z : R₂} (nz : σ z ≠ 0) (no : σ z ≠ 1)
    {G : R₂[X]} (red : G.map σ = X^p) :
    (X^(s+1) ∣ G ∧ (X-1)^(s+1) ∣ G-1 ∧ (X-C z)^(s+1) ∣ G-C z) ↔
    ∃ T : R₂[X], T.map σ = (L (σ z))^s ∧ (L z).comp G = L z * T^2 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have two : IsUnit (2:R₂) := by
    apply prime_power_unit (by decide) σ
    rw [map_ofNat,← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
  exact double_cover eq σ (prime_power_unit (by decide) σ) (square_kernel σ) two
    nz no (ZMod.pow_card _) red

/-- The coefficient of y at the zero section has a nonzero first correction.
The reduction alone gives no such information. -/
theorem ordinate_nonzero (eq : p = 2*s+1) (σ : R₂ →+* ZMod p)
    {z : R₂} (nz : σ z ≠ 0) (no : σ z ≠ 1)
    {G T : R₂[X]} (red : G.map σ = X^p) (degree : G.natDegree ≤ 3*s+1)
    (ord : T.map σ = (L (σ z))^s) (cover : (L z).comp G = L z * T^2) :
    T.eval 0 ≠ 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨ker,res⟩ := residue σ
  have units (j : ℕ) (pos : 0 < j) (le : j ≤ s+1) : IsUnit (j:R₂) := by
    apply prime_power_unit (by decide) σ
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.le_of_dvd pos d).not_gt (by omega)
  obtain ⟨a,b,c⟩ := (cover_iff eq σ nz no red).mpr ⟨T,ord,cover⟩
  have nil := square_kernel σ (T-(L z)^s) (by simp [ord])
  have zero := eval_eq_zero_of_dvd_of_eval_eq_zero a (x := 0) (by simp)
  have cop (w : R₂) (ne : σ w ≠ 0) : IsCoprime X (G-C w) := by
    have h : IsUnit ((G-C w).eval 0) := by
      apply prime_power_unit (by decide) σ
      simp [zero,ne]
    simpa using coprime_at h
  intro van
  have ca : IsCoprime X (G-1) := by simpa using cop 1 (by simp)
  exact exact_zero eq σ ker res units nz no red degree b c
    (extra_order (by omega) nil cover ca (cop z nz) van)

/-- Even a single critical mark at zero is impossible at the third order.
Only the degree bound on the reduction modulo p² is required. -/
theorem prime_cube (eq : p = 2*s+1) (τ : R₃ →+* R₂) (σ : R₂ →+* ZMod p)
    {z : R₃} (nz : σ (τ z) ≠ 0) (no : σ (τ z) ≠ 1)
    {G T : R₃[X]} (red : (G.map τ).map σ = X^p) (degree : (G.map τ).natDegree ≤ 3*s+1)
    (ord : (T.map τ).map σ = (L (σ (τ z)))^s)
    (cover : (L z).comp G = L z * T^2) : ¬X^2 ∣ G := by
  intro order
  have unit : IsUnit z := prime_power_unit (by decide) (σ.comp τ) z nz
  have square := ordinate_square unit order cover
  have vanish : (T.map τ).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero]
    exact square_zero_descends τ _ square
  have reduced : (L (τ z)).comp (G.map τ) = L (τ z) * (T.map τ)^2 := by
    simpa only [Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,
      Polynomial.map_X,Polynomial.map_C,Polynomial.map_pow] using
      congrArg (Polynomial.map τ) cover
  exact ordinate_nonzero eq σ nz no red degree ord reduced vanish

end ArithmeticLine.Legendre
