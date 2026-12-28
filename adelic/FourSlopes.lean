import CoverBranch
import CoverInfinity
import CoverScalar

/-!
# The loss of contact at all four sections

At the third order and thereafter every branch section is fixed
with a common nonzero slope. The double cover thus persists,
although none of the four higher contacts persists.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

namespace CoverLift

variable [Fact p.Prime] {a : ZMod p} {m : ℕ} {σ : ZMod (p^m) →+* ZMod p}

local notation "B" => ZMod (p^m)

theorem finite_slope (pos : 0 < m) (nz : a ≠ 0) (no : a ≠ 1)
    (x : CoverLift σ p s a) {c : B} (h : Polynomial.wronskian x.D (X^p+x.A) = C c*x.T)
    (r : B) (mark : r = 0 ∨ r = 1 ∨ r = x.z) :
    let N := X^p+x.A
    N.eval r = r*x.D.eval r ∧ x.T.eval r = c*(x.D.eval r)^2 ∧
      (derivative N).eval r-r*(derivative x.D).eval r = c^2*x.D.eval r := by
  apply x.branch_slope pos h
  · rcases mark with h|h|h <;> simp [h]
  apply prime_power_unit pos σ
  rcases mark with hr|hr|hr
  · simp [hr,derivative_mul,x.section_eq,nz]
  · simp [hr,derivative_mul,x.section_eq,sub_ne_zero.mpr no.symm]
  simp [hr,derivative_mul,x.section_eq,nz,sub_ne_zero.mpr no]

/-- At every order from p³ onwards, the derivative in the reciprocal
chart and the three derivatives on the finite chart are all c² ≠ 0. -/
theorem four_slopes (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1) (large : 3 ≤ m)
    (x : CoverLift σ p s a) :
    ∃ c : B, Polynomial.wronskian x.D (X^p+x.A) = C c*x.T ∧ c^2 ≠ 0 ∧
      x.D.coeff (p-1) = c^2 ∧
      ∀ r : B, r = 0 ∨ r = 1 ∨ r = x.z →
        (X^p+x.A).eval r = r*x.D.eval r ∧
        (derivative (X^p+x.A)).eval r-r*(derivative x.D).eval r = c^2*x.D.eval r := by
  have pos : 0 < m := by omega
  obtain ⟨c,h,_⟩ := x.differential pos nz no
  refine ⟨c,h,x.square_nonzero eq nz no large h,(x.slope_infinity pos h).2,fun r mark => ?_⟩
  obtain ⟨fixed,_,slope⟩ := x.finite_slope pos nz no h r mark
  exact ⟨fixed,slope⟩

/-- The denominator has its full permitted degree. Each finite
linear factor divides the corresponding difference exactly once. -/
theorem simple_contacts (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1) (large : 3 ≤ m)
    (x : CoverLift σ p s a) :
    x.D.natDegree = p-1 ∧ ∀ r : B, r = 0 ∨ r = 1 ∨ r = x.z →
      (X-C r) ∣ X^p+x.A-C r*x.D ∧ ¬(X-C r)^2 ∣ X^p+x.A-C r*x.D := by
  obtain ⟨c,_,ne,top,all⟩ := x.four_slopes eq nz no large
  refine ⟨le_antisymm (Nat.le_sub_one_of_lt x.den) ?_,fun r mark => ?_⟩
  · exact le_natDegree_of_ne_zero (top.trans_ne ne)
  obtain ⟨fixed,slope⟩ := all r mark
  constructor
  · rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_mul,eval_C,fixed,sub_self]
  intro h
  have d := pow_sub_one_dvd_derivative_of_pow_dvd h
  have zero := eval_eq_zero_of_dvd_of_eval_eq_zero d (x := r) (by simp)
  rw [derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,eval_sub,eval_mul,
    eval_C,slope] at zero
  have unit := prime_power_unit (by omega : 0 < m) σ _ (show σ (x.D.eval r) ≠ 0 by
    rw [x.denominator_at]; exact one_ne_zero)
  exact ne (unit.mul_right_cancel (zero.trans (zero_mul _).symm))

end CoverLift
end ArithmeticLine.Legendre
