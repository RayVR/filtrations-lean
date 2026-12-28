import HarmonicParameter
import LegendreTest

/-!
# One rational test at every ordinary harmonic prime

The degree-four map has integer coefficients independent of p.
At each prime p congruent to one modulo four, the ordinary
cover commutes with this map over the p-adic integers.
-/
noncomputable section
open PowerSeries PadicInt

namespace ArithmeticLine.Branch

open Legendre.CoverLift

variable {R : Type} [CommRing R] {p s : ℕ} [Fact p.Prime]

/-- The formal expansion of 4X(1−X²)/(1+X²)². -/
theorem harmonic_test (R : Type) [CommRing R] :
    ∃ G : R⟦X⟧, (1+X^2)^2*G = 4*X*(1-X^2) ∧ preserves (legendre (-1)) 1 4 G := by
  obtain ⟨G,h,g⟩ := degree_four (z := (-1:R)) (isUnit_one.neg)
  rw [map_neg,map_one] at h
  exact ⟨G,by linear_combination h,g⟩

local notation "Z" => ℤ_[p]
local notation "res" => (toZMod (p := p))

/-- All these lifts have the same fourth mark and pass the same rational
test. Their coefficients live in their respective p-adic rings. -/
theorem common_test (eq : p = 2*s+1) (hs : Even s) :
    ∃ (x : Legendre.CoverLift res p s (-1)) (F G : Z⟦X⟧),
      x.z = -1 ∧ (x.D : Z⟦X⟧)*F =
        (((Polynomial.X^p+x.A) : Polynomial Z) : Z⟦X⟧) ∧
      (1+X^2)^2*G = 4*X*(1-X^2) ∧
      constantCoeff (derivative F) ≠ 0 ∧ subst G F = subst F G ∧
      ∀ H : Z⟦X⟧, constantCoeff H = 0 →
        (subst G H = subst H G ↔
          preserves (legendre (-1)) 1 (constantCoeff (derivative H)) H) := by
  have nz : (-1:ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have no := harmonic_distinct eq
  obtain ⟨x⟩ := padic_exists eq nz no ((harmonic_hasse eq).mpr hs)
  obtain ⟨F,prod,ne,f,comm⟩ := x.padic_series eq nz no
  obtain ⟨G,h,g⟩ := harmonic_test Z
  have fixed := x.harmonic_parameter eq
  rw [fixed] at comm
  exact ⟨x,F,G,fixed,prod,h,f.2.1.trans_ne ne,comm G 4 (by norm_num) g,
    fun _ h₀ => single_test (neg_ne_zero.mpr one_ne_zero) g h₀ rfl⟩

end ArithmeticLine.Branch
