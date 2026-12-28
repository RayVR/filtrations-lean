import CommonTest

/-!
# The third coefficient of the commutator at five

The two rational expressions are regular at zero over any ring.
Only their leading coefficients, four and minus five, enter the
first possible discrepancy. The answer is −300.
-/
noncomputable section
open PowerSeries

namespace ArithmeticLine.Branch

variable {R : Type} [CommRing R] {n k : ℕ} {a b : R} {F G U H : R⟦X⟧}

theorem test_origin (test : (1+X^2)^2*G = 4*X*(1-X^2)) :
    ∃ g : R⟦X⟧, G = X*g ∧ constantCoeff g = 4 := by
  have z : constantCoeff G = 0 := by
    have v := congrArg constantCoeff test
    simpa [map_ofNat] using v
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr z
  have e : (1+X^2)^2*g = 4*(1-X^2) := by
    apply X_mul_injective
    linear_combination test
  exact ⟨g,rfl,by simpa [map_ofNat] using congrArg constantCoeff e⟩

theorem line_origin (line : (1-5*X^2)*H = X^5-5*X^3) :
    ∃ h : R⟦X⟧, H = X^3*h ∧ constantCoeff h = -5 := by
  have unit : IsUnit (1-5*X^2:R⟦X⟧) := by rw [isUnit_iff_constantCoeff]; simp
  have d : X^3 ∣ H := unit.dvd_mul_left.mp (by rw [line]; exact ⟨X^2-5,by ring⟩)
  obtain ⟨h,rfl⟩ := d
  have e : (1-5*X^2)*h = X^2-5 := by
    apply X_pow_mul_cancel (k := 3)
    linear_combination line
  exact ⟨h,rfl,by simpa [map_ofNat] using congrArg constantCoeff e⟩

theorem third_coefficient (test : (1+X^2)^2*G = 4*X*(1-X^2))
    (line : (1-5*X^2)*H = X^5-5*X^3) :
    coeff 3 (subst G H-subst H G : R⟦X⟧) = -300 := by
  obtain ⟨g,rfl,cg⟩ := test_origin test
  obtain ⟨h,rfl,ch⟩ := line_origin line
  have a₀ : constantCoeff (X*g) = 0 := by simp
  have b₀ : constantCoeff (X^3*h) = 0 := by simp
  have a := HasSubst.of_constantCoeff_zero' a₀
  have b := HasSubst.of_constantCoeff_zero' b₀
  rw [subst_mul a,subst_pow a,subst_X a,subst_mul b,subst_X b,mul_pow,
    mul_assoc,mul_assoc,← mul_sub,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_constantCoeff,map_sub,map_mul,map_pow,cg,subst_at_zero a₀,ch,
    map_mul,subst_at_zero b₀,cg,ch]
  norm_num

end ArithmeticLine.Branch
