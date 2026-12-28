import FiveAgreement

/-!
# One finite test separates the lifts

Write G = 4X(1−X²)/(1+X²)² and H = (X⁵−5X³)/(1−5X²).
The ordinary cover map F commutes with G. Its reduction modulo
25 is H, so H commutes with G at that precision. Modulo 125
the third coefficient of the difference is nonzero.
-/
noncomputable section
open PowerSeries PadicInt

namespace ArithmeticLine.Branch

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "Z" => ℤ_[5]
local notation "red₂" => PowerSeries.map (toZModPow (p := 5) 2)
local notation "red₃" => PowerSeries.map (toZModPow (p := 5) 3)

private theorem reduce_subst {F G : Z⟦X⟧} (zero : constantCoeff G = 0) :
    red₂ (subst G F) = subst (red₂ G) (red₂ F) :=
  PowerSeries.map_subst (HasSubst.of_constantCoeff_zero' zero) F

theorem five_test :
    ∃ (x : Legendre.CoverLift (toZMod (p := 5)) 5 2 (-1)) (F G H : Z⟦X⟧),
      x.z = -1 ∧ (x.D : Z⟦X⟧)*F = (((Polynomial.X^5+x.A) : Polynomial Z) : Z⟦X⟧) ∧
      (1+X^2)^2*G = 4*X*(1-X^2) ∧ (1-5*X^2)*H = X^5-5*X^3 ∧
      subst G F = subst F G ∧ red₂ F = red₂ H ∧
      red₂ (subst G H) = red₂ (subst H G) ∧
      coeff 3 (subst G H-subst H G : Z⟦X⟧) = -300 ∧
      red₃ (subst G H) ≠ red₃ (subst H G) := by
  have dim : 5 = 2*2+1 := rfl
  have nz : (-1:ZMod 5) ≠ 0 := by decide
  have no := Legendre.CoverLift.harmonic_distinct dim
  obtain ⟨x⟩ := Legendre.CoverLift.padic_exists dim nz no
    ((Legendre.CoverLift.harmonic_hasse dim).mpr (by decide))
  obtain ⟨F,prod,_,f,comm⟩ := x.padic_series dim nz no
  obtain ⟨G,test,g⟩ := harmonic_test Z
  have fixed := x.harmonic_parameter dim
  rw [fixed] at comm
  have fg := comm G 4 (by norm_num) g
  have unit : IsUnit (1-5*X^2:Z⟦X⟧) := by rw [isUnit_iff_constantCoeff]; simp
  obtain ⟨H,h⟩ := isUnit_iff_forall_dvd.mp unit (X^5-5*X^3)
  have line := h.symm
  have same := Legendre.five_same_series x prod line
  have first := third_coefficient test line
  refine ⟨x,F,G,H,fixed,prod,test,line,fg,same,?_,first,?_⟩
  · have h₀ : constantCoeff H = 0 := by
      obtain ⟨v,e,_⟩ := line_origin line
      simp [e]
    rw [reduce_subst g.1,reduce_subst h₀,← same,← reduce_subst g.1,← reduce_subst f.1,fg]
  intro bad
  have zero : red₃ (subst G H-subst H G) = 0 := by rw [map_sub,bad,sub_self]
  have v := congrArg (coeff 3) zero
  rw [coeff_map,first,map_neg,map_ofNat,map_zero] at v
  exact (by decide : (-300 : ZMod 125) ≠ 0) v

end ArithmeticLine.Branch
