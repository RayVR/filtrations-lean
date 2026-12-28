import BranchCommutation

/-!
# The first possible discrepancy actually occurs

Over the field with p = 2s+1 elements the maps X(1+X^s)^2
and bX preserve the same tensor (dX)^2/X up to their respective
multipliers. A generator b gives a discrepancy at degree s+1.
-/
noncomputable section
open PowerSeries

namespace ArithmeticLine.Branch

variable {R : Type} [CommRing R] {n k : ℕ} {a b : R} {F G U H : R⟦X⟧}

private theorem one_subst (zero : constantCoeff G = 0) :
    subst G (1 : R⟦X⟧) = 1 := by
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' zero),map_one]

private theorem scaling (b : R) : preserves 1 1 b (C b*X) := by
  have z : constantCoeff (C b*X) = 0 := by simp
  refine ⟨z,?_,?_⟩
  · rw [derivative_C_mul_X,constantCoeff_C]
  rw [derivative_C_mul_X,one_subst z]
  ring

variable {p s : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "bend" s:max => (X*(1+X^s)^2 : K⟦X⟧)

private theorem bend_derivative (eq : p = 2*s+1) :
    derivative (bend s) = 1+X^s := by
  have zero : (2:K)*s+1 = 0 := by
    have h := CharP.cast_eq_zero K p
    conv at h => lhs; arg 1; rw [eq]
    push_cast at h
    exact h
  have unit : (2:K)*(s+1) = 1 := by linear_combination zero
  have expand : bend s = X+C (2:K)*X^(s+1)+X^p := by
    rw [map_ofNat,pow_succ X s,show (X:K⟦X⟧)^p = X^(2*s+1) by conv_lhs => arg 2; rw [eq],
      pow_succ X (2*s),mul_comm 2 s,pow_mul]
    ring
  rw [expand,map_add,map_add,derivative_X,derivative_C_mul_X_pow,derivative_X_pow,
    CharP.cast_eq_zero K p, map_zero,Nat.succ_sub_one,Nat.cast_succ,unit,map_one]
  ring

private theorem bend_preserves (eq : p = 2*s+1) (pos : 0 < s) :
    preserves 1 1 1 (bend s) := by
  have z : constantCoeff (bend s) = 0 := by simp
  refine ⟨z,?_,?_⟩
  · simp [bend_derivative eq,zero_pow pos.ne']
  rw [bend_derivative eq,one_subst z,map_one]
  ring

private theorem leading_change (pos : 0 < s) (b : K) :
    coeff (s+1) (subst (C b*X) (bend s)-subst (bend s) (C b*X) : K⟦X⟧) =
      b*(b^s-1)*2 := by
  have z : constantCoeff (C b*X) = 0 := by simp
  have u : constantCoeff (bend s) = 0 := by simp
  have h := HasSubst.of_constantCoeff_zero' z
  have j := HasSubst.of_constantCoeff_zero' u
  have e : (subst (C b*X) (bend s)-subst (bend s) (C b*X) : K⟦X⟧) =
      X^(s+1)*(C b*((C b)^s-1)*(2+((C b)^s+1)*X^s)) := by
    rw [subst_mul h,subst_X h,subst_pow h,subst_add h,one_subst z,subst_pow h,subst_X h,
      subst_mul j,subst_C,subst_X j]
    change C b*X*(1+(C b*X)^s)^2-C b*(bend s) = _
    rw [pow_succ,mul_pow]
    ring
  rw [e,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff]
  simp [zero_pow pos.ne',map_ofNat]

/-- The universal bound for quadratic tensors is sharp at every odd prime. -/
theorem sharp (eq : p = 2*s+1) :
    ∃ (b : K) (F G : K⟦X⟧), b ≠ 0 ∧ preserves 1 1 1 F ∧ preserves 1 1 b G ∧
      X^(s+1) ∣ (subst G F-subst F G : K⟦X⟧) ∧
      coeff (s+1) (subst G F-subst F G : K⟦X⟧) ≠ 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have pos : 0 < s := by omega
  obtain ⟨b,h⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at h
  have bad : (b:K)^s ≠ 1 := by
    intro e
    have d := orderOf_dvd_of_pow_eq_one (show b^s = 1 from Units.ext (by simpa using e))
    rw [h] at d
    have := Nat.le_of_dvd pos d
    omega
  have two : (2:K) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
  have f := bend_preserves eq pos
  have g := scaling (b:K)
  refine ⟨b,bend s,_,b.ne_zero,f,g,quadratic_commute eq f g (by simp) one_ne_zero b.ne_zero,?_⟩
  rw [leading_change pos]
  exact mul_ne_zero (mul_ne_zero b.ne_zero (sub_ne_zero.mpr bad)) two

end ArithmeticLine.Branch
