import BranchCommutation

/-!
# A single test map for a common tensor

Suppose a test map G fixes the origin and scales the tensor by b.
If the powers of b are distinct, every series fixing the origin
and commuting with G must scale the same tensor. The argument
works directly with the error in the tensor equation.
-/
noncomputable section
open PowerSeries

namespace ArithmeticLine.Branch

variable {R : Type} [CommRing R] {n k : ℕ} {a b : R} {F G U H : R⟦X⟧}

private theorem vanishing_error {E W : R⟦X⟧} [IsDomain R]
    (g₀ : constantCoeff G = 0) (g₁ : constantCoeff (derivative G) = b)
    (sep : Function.Injective fun i : ℕ => b^i) (w : constantCoeff W = b^(k+1))
    (van : X^(k+1) ∣ E) (eq : C b*subst G E = E*W) : E = 0 := by
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr g₀
  have zero : constantCoeff g = b := by
    simpa [Derivation.leibniz,smul_eq_mul] using g₁
  have hg := HasSubst.of_constantCoeff_zero' g₀
  have all (i : ℕ) : X^(k+1+i) ∣ E := by
    induction i with
    | zero => exact van
    | succ i ih =>
      obtain ⟨J,h⟩ := ih
      have e : C b*g^(k+1+i)*subst (X*g) J = J*W := by
        apply X_pow_mul_cancel (k := k+1+i)
        have c := eq
        rw [h,subst_mul hg,subst_pow hg,subst_X hg,mul_pow] at c
        linear_combination c
      have c := congrArg constantCoeff e
      rw [map_mul,map_mul,constantCoeff_C,map_pow,zero,subst_at_zero g₀,map_mul,w] at c
      have z : constantCoeff J = 0 := by
        by_contra nz
        rw [mul_comm (constantCoeff J),← pow_succ' b] at c
        have := sep (mul_right_cancel₀ nz c)
        omega
      rw [h,← Nat.add_assoc,pow_succ]
      exact mul_dvd_mul (dvd_refl _) (X_dvd_iff.mpr z)
  ext i
  rw [map_zero]
  exact X_pow_dvd_iff.mp (all i) i (by omega)

/-- The defect of F at weight k+1 vanishes to order at least k+1.
This uses only the value of F and its first derivative. -/
private theorem initial_vanishing (f₀ : constantCoeff F = 0)
    (f₁ : constantCoeff (derivative F) = a) (U : R⟦X⟧) (k : ℕ) :
    X^(k+1) ∣ X^k*U*(derivative F)^(k+1)-C a*F^k*subst F U := by
  obtain ⟨f,rfl⟩ := X_dvd_iff.mpr f₀
  have zero : constantCoeff f = a := by simpa [Derivation.leibniz,smul_eq_mul] using f₁
  have d : X ∣ U*(derivative (X*f))^(k+1)-C a*f^k*subst (X*f) U := by
    rw [X_dvd_iff,map_sub,map_mul,map_pow,f₁,map_mul,map_mul,constantCoeff_C,
      map_pow,zero,subst_at_zero f₀,pow_succ]
    ring
  rw [pow_succ X k]
  convert mul_dvd_mul (dvd_refl (X^k)) d using 1
  rw [mul_pow X]
  ring

/-- The centralizer of a test map with distinct powers of its multiplier
preserves the specified tensor. -/
theorem of_commuting [IsDomain R] (g : preserves U k b G)
    (sep : Function.Injective fun i : ℕ => b^i) (f₀ : constantCoeff F = 0)
    (f₁ : constantCoeff (derivative F) = a) (comm : subst G F = subst F G) :
    preserves U k a F := by
  obtain ⟨g₀,g₁,g⟩ := g
  have hf := HasSubst.of_constantCoeff_zero' f₀
  have hg := HasSubst.of_constantCoeff_zero' g₀
  have d := congrArg derivative comm
  rw [derivative_subst hg,derivative_subst hf] at d
  have s := congrArg (subst F) g
  rw [subst_mul hf,subst_mul hf,subst_pow hf,subst_X hf,subst_pow hf,subst_mul hf,
    subst_mul hf,subst_C,subst_pow hf,subst_comp_subst_apply hg hf] at s
  change F^k*subst F U*(subst F (derivative G))^(k+1) =
    C b*(subst F G)^k*subst (subst F G) U at s
  refine ⟨f₀,f₁,sub_eq_zero.mp ?_⟩
  apply vanishing_error (W := (subst F (derivative G))^(k+1)) g₀ g₁ sep
    (by rw [map_pow,subst_at_zero f₀,g₁]) (initial_vanishing f₀ f₁ U k)
  rw [subst_sub hg,subst_mul hg,subst_mul hg,subst_pow hg,subst_X hg,subst_pow hg,
    subst_mul hg,subst_mul hg,subst_C,subst_pow hg,subst_comp_subst_apply hf hg,comm]
  have chain := congrArg (fun P : R⟦X⟧ => P^(k+1)) d
  simp only [mul_pow] at chain
  change C b*(G^k*subst G U*(subst G (derivative F))^(k+1)-
      C a*(subst F G)^k*subst (subst F G) U) = _
  linear_combination X^k*U*chain - (subst G (derivative F))^(k+1)*g + C a*s

end ArithmeticLine.Branch
