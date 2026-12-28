import Mathlib

/-!
# A common differential at a branch point

For a series U with nonzero constant term, take the tensor
(dX)^(k+1)/(X^k U). The pullback identity uses no division.
It therefore has a meaning even in residue characteristic.
-/
noncomputable section
open PowerSeries

namespace ArithmeticLine.Branch

variable {R : Type} [CommRing R] {n k : ℕ} {a b : R} {F G U H : R⟦X⟧}

/-- F fixes zero, has derivative a there, and multiplies the
specified differential tensor by a. -/
def preserves (U : R⟦X⟧) (k : ℕ) (a : R) (F : R⟦X⟧) : Prop :=
  constantCoeff F = 0 ∧ constantCoeff (derivative F) = a ∧
    X^k * U * (derivative F)^(k+1) = C a * F^k * subst F U

theorem subst_at_zero (zero : constantCoeff G = 0) (U : R⟦X⟧) :
    constantCoeff (subst G U : R⟦X⟧) = constantCoeff U := by
  exact constantCoeff_subst_of_constantCoeff_zero zero U

/-- The chain rule multiplies the two scalars. -/
theorem preserves.comp (f : preserves U k a F) (g : preserves U k b G) :
    preserves U k (a*b) (subst G F) := by
  obtain ⟨f₀,f₁,f⟩ := f
  obtain ⟨g₀,g₁,g⟩ := g
  have hf := HasSubst.of_constantCoeff_zero' f₀
  have hg := HasSubst.of_constantCoeff_zero' g₀
  refine ⟨(subst_at_zero g₀ F).trans f₀,?_,?_⟩
  · rw [derivative_subst hg,map_mul,subst_at_zero g₀,f₁,g₁]
  have eq := congrArg (subst G) f
  rw [subst_mul hg,subst_mul hg,subst_pow hg,subst_X hg,subst_pow hg,subst_mul hg,
    subst_mul hg,subst_C,subst_pow hg,subst_comp_subst_apply hf hg] at eq
  change G^k * subst G U * (subst G (derivative F))^(k+1) =
    C a * (subst G F)^k * subst (subst G F) U at eq
  rw [derivative_subst hg,mul_pow,map_mul]
  linear_combination (subst G (derivative F))^(k+1)*g + C b*eq

/-- Substituting congruent series without a constant term preserves
every specified finite order of congruence. -/
theorem substitution_order (f : constantCoeff F = 0) (g : constantCoeff G = 0)
    (same : X^n ∣ F-G) (U : R⟦X⟧) : X^n ∣ (subst F U - subst G U : R⟦X⟧) := by
  have hf := HasSubst.of_constantCoeff_zero' f
  have hg := HasSubst.of_constantCoeff_zero' g
  induction n generalizing U with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    have dv : X ∣ U-C (constantCoeff U) := X_dvd_iff.mpr (by simp)
    obtain ⟨V,v⟩ := dv
    have part := ih ((pow_dvd_pow X (Nat.le_succ n)).trans same) V
    have mul : X^(n+1) ∣ F*(subst F V - subst G V : R⟦X⟧) := by
      rw [pow_succ']
      exact mul_dvd_mul (X_dvd_iff.mpr f) part
    rw [sub_eq_iff_eq_add.mp v,subst_add hf,subst_add hg,subst_C,subst_C,
      subst_mul hf,subst_mul hg,subst_X hf,subst_X hg]
    convert mul.add (same.mul_right (subst G V)) using 1
    ring

end ArithmeticLine.Branch
