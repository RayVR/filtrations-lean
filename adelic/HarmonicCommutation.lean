import HarmonicDiscrepancy
import CompositionJet

/-!
# High-order harmonic pullbacks do not commute

The public interpolation theorem chooses one rational map at a time.
A simultaneous family of commuting lifts of Frobenius would impose an
extra requirement. For distinct prime degrees with higher contacts at
all four points, no choice of these maps meets that requirement.
-/
noncomputable section
open Finset Polynomial

namespace ArithmeticLine.Harmonic

variable {F : Type} [Field F] {s k t l q : ℕ}

open ParabolicBundle OnePoint Filter

variable [CharZero F]

/-- The first nonzero term in the affine chart is fixed by the four orders. -/
theorem fourOrders.first_term {φ : RationalMap F} (h : fourOrders s k (-1) φ)
    (sep : s < k) (hs : Even s) (hk : Odd k) :
    ∃ A B : F[X], B.eval 0 ≠ 0 ∧
      A.eval 0/B.eval 0 = -(nodeFactor s k 0 : F) / nodeFactor s k k ∧
      ∀ x : F, B.eval x ≠ 0 → φ x = ((x^k*(A.eval x/B.eval x) : F) : OnePoint F) := by
  let N := localExpansion (0:F) (φ.coord 0)
  let D := localExpansion (0:F) (φ.coord 1)
  obtain ⟨dv,d,ram⟩ := h.chart sep
  obtain ⟨A,prod⟩ := dv
  refine ⟨A,D,by rw [← coeff_zero_eq_eval_zero]; exact d,?_,fun x hx => ?_⟩
  · have c := harmonic_coefficient sep hs hk (N := N) (D := D) d ram
    change N = X^k*A at prod
    rw [prod,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
      coeff_zero_eq_eval_zero] at c
    exact c
  rw [affine_value φ x hx,prod,eval_mul,eval_pow,eval_X,mul_div_assoc]

/-- The compositions disagree outside a finite set. Only the larger
degree needs to be prime. -/
theorem different_off_finite [Fact q.Prime] {φ ψ : RationalMap F}
    (f : fourOrders s k (-1) φ) (g : fourOrders t l (-1) ψ)
    (left : s < k) (hs : Even s) (hk : Odd k) (hard : 2 ≤ k)
    (right : t < l) (ht : Even t) (hl : Odd l) (pos : 0 < t)
    (small : k+s < q) (degree : l+t = q) :
    ∀ᶠ x : F in cofinite, φ (ψ x) ≠ ψ (φ x) := by
  obtain ⟨A,B,b,ratio,first⟩ := f.first_term left hs hk
  obtain ⟨Y,Z,z,value,second⟩ := g.first_term right ht hl
  by_contra comm
  have eq := leading_commute (by omega : 0 < k) (by omega : 0 < l) b z first second comm
  rw [ratio,value] at eq
  exact unequal_leading (F := F) small hard degree ht hl pos right eq

/-- Degrees five and seven both occur in the public construction.
The additional condition at square roots of −1 cannot restore commutation. -/
theorem five_seven (F : Type) [Field F] [CharZero F] :
    (∃ φ : RationalMap F, fourOrders 2 3 (-1) φ) ∧
    (∃ ψ : RationalMap F, fourOrders 2 5 (-1) ψ) ∧
    ∀ φ ψ : RationalMap F, fourOrders 2 3 (-1) φ → fourOrders 2 5 (-1) ψ →
      ¬ Function.Commute φ ψ := by
  obtain ⟨φ,h,_⟩ := harmonic_map (F := F) (s := 2) (k := 3) (by decide) (by decide)
  obtain ⟨ψ,g,_⟩ := harmonic_map (F := F) (s := 2) (k := 5) (by decide) (by decide)
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨⟨φ,h⟩,⟨ψ,g⟩,fun f g u v comm => ?_⟩
  obtain ⟨x,ne⟩ := (different_off_finite (q := 7) u v (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl).exists
  exact ne (comm x)

end ArithmeticLine.Harmonic
