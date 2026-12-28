import AffineCover
import PrimeCube
import OrdinaryTower

/-!
# Classification of the normalized covers

At every order above the residue field the cover equation has
a solution exactly in the ordinary case. No separate condition
on the order at infinity is required.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

variable {S : Type} [CommRing S] {e : R} {u : K} {σ : R →+* K}
  {ρ : S →+* K} {τ : R →+* S}

namespace CoverLift

variable [Fact p.Prime] {a : ZMod p}
local notation "R₂" => ZMod (p^2)
local notation "R₃" => ZMod (p^3)

theorem prime_ideal (σ : R₂ →+* ZMod p) : ∀ x, σ x = 0 ↔ (p:R₂) ∣ x := by
  intro x
  refine ⟨(residue σ).2 x,?_⟩
  rintro ⟨y,rfl⟩
  rw [map_mul,map_natCast,CharP.cast_eq_zero (ZMod p) p,zero_mul]

omit [Fact p.Prime] in
theorem p_square : (p:R₂)^2 = 0 := by
  rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]

/-- At the second order a normalized cover automatically gives the
balanced contacts in the finite chart. -/
theorem affine_contacts (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1)
    {σ : R₂ →+* ZMod p} (x : CoverLift σ p s a) :
    ∃ G : R₂[X], x.D*G = X^p+x.A ∧ G.map σ = X^p ∧ G.natDegree ≤ 3*s+1 ∧
      X^(s+1) ∣ G ∧ (X-1)^(s+1) ∣ G-1 ∧ (X-C x.z)^(s+1) ∣ G-C x.z := by
  obtain ⟨G,T,h,_,size,red,ord,cover⟩ :=
    affine_square eq (prime_ideal σ) (residue σ).1 p_square x
  have h₀ := x.section_eq.trans_ne nz
  have h₁ := x.section_eq.trans_ne no
  rw [← x.section_eq] at ord
  exact ⟨G,h,red,size,(cover_iff eq σ h₀ h₁ red).mpr ⟨T,ord,cover⟩⟩

/-- A lift through p² forces the Hasse invariant to be nonzero. -/
theorem ordinary_of_square (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1)
    {σ : R₂ →+* ZMod p} (x : CoverLift σ p s a) : hasse s a ≠ 0 := by
  obtain ⟨G,_,red,bound,contacts⟩ := affine_contacts eq nz no x
  let ρ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have h : ρ = σ := Subsingleton.elim _ _
  have lift : ρ x.z = a := by rw [h,x.section_eq]
  have reduction : G.map ρ = X^p := by rw [h,red]
  exact (prime_square eq nz no).1.mp ⟨(x.z,G),lift,⟨reduction,bound⟩,contacts⟩

/-- A classification over every finite quotient above the residue field.
The unique lifts commute with all reductions, by uniqueness at the target. -/
theorem classification (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1)
    (n : ℕ) (σ : ZMod (p^(n+2)) →+* ZMod p) :
    (Nonempty (CoverLift σ p s a) ↔ hasse s a ≠ 0) ∧ Subsingleton (CoverLift σ p s a) := by
  have needed (x : CoverLift σ p s a) : hasse s a ≠ 0 := by
    let τ := ZMod.castHom (pow_dvd_pow p (by omega : 2 ≤ n+2)) R₂
    let ρ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    exact ordinary_of_square eq nz no (x.reduce τ ρ (Subsingleton.elim _ _))
  refine ⟨⟨fun ⟨x⟩ => needed x,fun ord => ?_⟩,⟨fun x y => ?_⟩⟩
  · exact ⟨(ordinary_tower eq nz no ord (n+1) σ).choose⟩
  obtain ⟨z,hz⟩ := ordinary_tower eq nz no (needed x) (n+1) σ
  exact (hz x).trans (hz y).symm

end CoverLift
end ArithmeticLine.Legendre
