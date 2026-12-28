import FourMarks
import FiniteLifts
import OddPullback

/-!
# A countable test for the odd pullback can fail

The change of variable x ↦ 1-x takes the fourth mark t to u = 1-t.
At t = 2 the four points are harmonic. For any sequence of selected
points over the primorial, one parameter works for all the odd
orders at once. Every finite test at the prescribed points succeeds.
The test at another point fails modulo its square. No map over the
field of rational germs realizes the required four orders.
-/

noncomputable section
open Hyperrat Filter Real TensorProduct ParabolicBundle
open scoped NNReal

namespace ArithmeticLine

open Harmonic

/-- The coefficient equations have a solution with nonzero reduction
modulo M. The order of the quotient is n+1. -/
def Harmonic.lifts {R : Type} [CommRing R] (M : Ideal R) (n s k : ℕ) (u : R) : Prop :=
  ∃ c : ℕ → R ⧸ M^(n+1), ramification s k c (Ideal.Quotient.mk (M^(n+1)) u) ∧
    ∃ j ∈ nodes s k,
      Ideal.Quotient.factor (Ideal.pow_le_self n.succ_ne_zero : M^(n+1) ≤ M) (c j) ≠ 0

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale} {r t : integers L}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)
local notation "B" => (lowIntegers L)
local notation "E" => (smallHeightField L)

private theorem residue_char_zero {R S : Type} [CommRing R] [CharZero R] [CommRing S]
    [Algebra R S] {M : Ideal S} (disjoint : ∀ b : R, algebraMap R S b ∈ M → b = 0) :
    CharZero (S ⧸ M) := by
  have inj : Function.Injective (algebraMap R (S ⧸ M)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [IsScalarTower.algebraMap_apply R S (S ⧸ M),Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at hx
    exact disjoint x hx
  constructor
  intro a b h
  exact Nat.cast_injective (R := R) (inj (by rw [map_natCast,map_natCast]; exact h))

private theorem at_point {M : Ideal A} (mx : M.IsMaximal)
    (test : ∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0)
    (res : t-2 ∈ M) (n : ℕ) {s k : ℕ} (sep : s < k)
    (hs : Even s) (hk : Odd k) (degree : 1 < k+s) :
    lifts M n s k (1-t) ↔ t-2 ∈ M^(n+1) := by
  let := residue_char_zero (avoids_constants test)
  have neg : 1-t+1 = -(t-2) := by ring
  have h : 1-t+1 ∈ M := by rw [neg]; exact M.neg_mem res
  exact (lift_iff mx n.succ_ne_zero h sep hs hk degree).trans (by rw [neg,neg_mem_iff])

private theorem no_map (high : t ∉ B)
    {s k : ℕ} (sep : s < k) (hs : Even s) (hk : Odd k) (degree : 1 < k+s) :
    ¬∃ φ : RationalMap K, fourOrders s k (1-(t : K)) φ := by
  rintro ⟨φ,hφ⟩
  have low := mem_smallHeightField_of_isAlgebraic (mark_algebraic E hφ sep hs hk degree)
  apply high
  have h := (smallHeightField L).sub_mem (one_mem E) low
  rw [sub_sub_cancel] at h
  exact h

variable (L) in
/-- Even all finite orders at a prescribed countable family cannot
decide whether the odd pullback exists. The parameter can have
excess log rate as small as desired. -/
theorem moving_obstruction :
    ∃ r : A, ↑(fun i => ((primorial ⌊L.val i⌋₊ : ℕ) : ℚ)) = (r : K).val ∧
    let X := {M : Ideal A | M.IsMaximal ∧ r ∈ M ∧
      (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A r ≠ 0}
    X.Nonempty ∧
    ∀ J : ℕ → Ideal A, (∀ i, J i ∈ X) → ∀ ε : ℝ, 0 < ε →
    ∃ (t : A) (N : Ideal A), N ∈ X ∧ t ∉ B ∧
      (∀ M ∈ X, t-2 ∈ M) ∧
      log (growthRate (r : K)) < log (growthRate ((t-2 : A) : K)) ∧
      log (growthRate ((t-2 : A) : K)) ≤ log (growthRate (r : K)) + ε ∧
      ∀ s k : ℕ, s < k → Even s → Odd k → 1 < k+s →
        (∀ i n : ℕ, lifts (J i) n s k (1-t)) ∧ ¬lifts N 1 s k (1-t) ∧
        ¬∃ φ : RationalMap K, fourOrders s k (1-(t : K)) φ := by
  obtain ⟨r,rep,_,_,ne,build⟩ := four_marks L
  refine ⟨r,rep,ne,?_⟩
  intro J inside ε pos
  obtain ⟨t,high,res,jets,⟨N,hN,move⟩,lb,ub⟩ := build J inside ε pos
  refine ⟨t,N,hN,high,fun M hm => (res M hm).1,lb,ub,?_⟩
  intro s k sep hs hk degree
  refine ⟨fun i n => ?_,?_,no_map high sep hs hk degree⟩
  · have h := inside i
    exact (at_point h.1 ⟨r,h.2.1,h.2.2⟩ (res _ h).1 n sep hs hk degree).mpr (jets i (n+1)).1
  intro lift
  have two := (at_point hN.1 ⟨r,hN.2.1,hN.2.2⟩ (res N hN).1 1 sep hs hk degree).mp lift
  have h := differential_of_square B two
  have c : KaehlerDifferential.D B A (2 : A) = 0 :=
    (KaehlerDifferential.D B A).map_algebraMap ⟨2,by norm_num⟩
  rw [map_sub,c,sub_zero] at h
  exact move h

end ArithmeticLine
