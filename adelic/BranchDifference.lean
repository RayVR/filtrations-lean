import BranchTensor

/-!
# First difference of two solutions of the tensor equation

Write the maps as Xf and Xg. If f−g starts at order n, its
coefficient is annihilated by U(0) a^k ((k+1)n+1). This
calculation uses no division and works over any commutative ring.
-/
noncomputable section
open PowerSeries

namespace ArithmeticLine.Branch

variable {R : Type} [CommRing R] {n k : ℕ} {a b : R} {F G U H : R⟦X⟧}

variable {f g : R⟦X⟧}

private theorem derivative_origin (f : R⟦X⟧) :
    constantCoeff (derivative (X*f)) = constantCoeff f := by
  simp [Derivation.leibniz,smul_eq_mul]

private theorem change_power (left : constantCoeff f = a) (right : constantCoeff g = a)
    (eq : f-g = X^n * H) (k : ℕ) :
    ∃ J : R⟦X⟧, f^k-g^k = X^n * J ∧
      a*constantCoeff J = (k:R) * a^k * constantCoeff H := by
  induction k with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨J,d,c⟩ := ih
    refine ⟨f^k*H+J*g,?_,?_⟩
    · rw [pow_succ,pow_succ]
      linear_combination f^k*eq + g*d
    rw [map_add,map_mul,map_mul,map_pow,left,right,Nat.cast_succ,pow_succ]
    linear_combination a*c

private theorem change_derivative (eq : f-g = X^n*H) :
    ∃ J : R⟦X⟧, derivative (X*f)-derivative (X*g) = X^n*J ∧
      constantCoeff J = (n+1:R)*constantCoeff H := by
  refine ⟨C (n+1:R)*H+X*derivative H,?_,?_⟩
  · rw [← map_sub,← mul_sub,eq,← mul_assoc,← pow_succ',
      Derivation.leibniz,derivative_X_pow_succ]
    simp only [smul_eq_mul]
    ring
  simp

theorem factored (h : preserves U k a (X*f)) :
    constantCoeff f = a ∧ U*(derivative (X*f))^(k+1) =
      C a*f^k*subst (X*f) U := by
  refine ⟨(derivative_origin f).symm.trans h.2.1,?_⟩
  apply X_pow_mul_cancel (k := k)
  have eq := h.2.2
  rw [mul_pow X] at eq
  linear_combination eq

/-- No assumption of characteristic zero, invertibility or reducedness. -/
theorem first_difference (left : preserves U k a (X*f)) (right : preserves U k a (X*g))
    (eq : f-g = X^n*H) :
    constantCoeff U * a^k * ((k+1:R)*n+1) * constantCoeff H = 0 := by
  obtain ⟨f₀,lf⟩ := factored left
  obtain ⟨g₀,rg⟩ := factored right
  obtain ⟨M,pow,pm⟩ := change_power f₀ g₀ eq k
  obtain ⟨J,d,j⟩ := change_derivative eq
  obtain ⟨L,pow',_⟩ := change_power left.2.1 right.2.1 d (k+1)
  have same : X^(n+1) ∣ X*f-X*g := by
    rw [← mul_sub,eq,← mul_assoc,← pow_succ']
    exact dvd_mul_right _ _
  obtain ⟨V,v⟩ := substitution_order left.1 right.1 same U
  have reduced : U*L = C a*M*subst (X*f) U + C a*g^k*X*V := by
    apply X_pow_mul_cancel (k := n)
    rw [pow_succ] at v
    linear_combination lf - rg - U*pow' + C a*subst (X*f) U*pow + C a*g^k*v
  have at_zero := congrArg constantCoeff reduced
  rw [map_mul,map_add,map_mul,map_mul,constantCoeff_C,subst_at_zero left.1,
    map_mul,map_mul,constantCoeff_X,mul_zero,zero_mul,add_zero,pm] at at_zero
  have lc : constantCoeff L = (k+1:R)*a^k*constantCoeff J := by
    obtain ⟨K,b,hk⟩ := change_power left.2.1 right.2.1 d k
    have e : L = (derivative (X*f))^k * J + K * derivative (X*g) := by
      apply X_pow_mul_cancel (k := n)
      rw [← pow',pow_succ,pow_succ]
      linear_combination (derivative (X*f))^k*d + derivative (X*g)*b
    rw [e,map_add,map_mul constantCoeff,map_mul constantCoeff,map_pow,left.2.1,right.2.1]
    linear_combination hk
  rw [lc,j] at at_zero
  linear_combination at_zero

end ArithmeticLine.Branch
