import Collective
import Joint
import Separation

/-!
# Finite orders over the primorial

The full family of maximal ideals over the primorial with nonzero
normal differential separates integer germs by finite orders.
No countable subfamily does. In fact, a nonzero germ of arbitrarily
small positive log rate can vanish to every order at every member
of the subfamily and fail even the residue test at another point.
-/

noncomputable section

open Hyperrat Filter Real TensorProduct
open scoped NNReal

namespace ArithmeticLine

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale} {r : integers L}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)
local notation "B" => (lowIntegers L)

theorem parameter_nonzero {M : Ideal A} (mx : M.IsMaximal)
    (mr : r ∈ M) (sf : Squarefree r)
    (test : ∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) :
    (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A r ≠ 0 := by
  have := integers_bezout L
  exact mt (conormal_test B mx (avoids_constants test) mr).mp
    (squarefree_not_mem_sq mx.isPrime sf)

variable (L) in
/-- At the scale L take the product r of the primes up to L.
All orders on its selected support determine each integer germ.
Any sequence of points misses a common germ at every order.
Another point detects that germ already modulo its maximal ideal. -/
theorem primorial_jets :
    ∃ r : A, ↑(fun i => ((primorial ⌊L.val i⌋₊ : ℕ) : ℚ)) = (r : K).val ∧
    Squarefree r ∧ r ∉ B ∧
    let X := {M : Ideal A | M.IsMaximal ∧ r ∈ M ∧
      (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A r ≠ 0}
    X.Nonempty ∧
    (∀ a : A, (∀ M ∈ X, ∀ n : ℕ, a ∈ M^n) → a = 0) ∧
    (∀ J : ℕ → Ideal A, (∀ i, J i ∈ X) → ∀ ε : ℝ, 0 < ε →
      ∃ z : A, z ≠ 0 ∧ 0 < log (growthRate (z : K)) ∧ log (growthRate (z : K)) ≤ ε ∧
        (∀ i n : ℕ, z ∈ (J i)^n) ∧ ∃ M ∈ X, z ∉ M) := by
  obtain ⟨r,rep,sf,big⟩ := primorial_germ L
  let X := {M : Ideal A | M.IsMaximal ∧ r ∈ M ∧
    (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A r ≠ 0}
  have high {z : A} (hz : z ∉ B) : 0 < log (growthRate (z : K)) := by
    apply Real.log_pos
    by_contra! h
    exact hz (show (z : K) ∈ smallHeightField L from
      ⟨integers_le_smallDenominatorRing z.2,NNReal.coe_le_one.mp h⟩)
  have outside {z : A} (nz : z ≠ 0)
      (small : log (growthRate (z : K)) < log (growthRate (r : K))) :
      ∃ M ∈ X, z ∉ M := by
    by_contra! all
    have le := joint_bound sf nz (n := 1) (fun M mx mr test => by
      rw [pow_one]
      exact all M ⟨mx,mr,parameter_nonzero mx mr sf test⟩)
    exact small.not_ge (by simpa using le)
  refine ⟨r,rep,sf,big,?_,?_,?_⟩
  · obtain ⟨M,m,_⟩ := outside (z := 1) one_ne_zero (by simpa using high big)
    exact ⟨M,m⟩
  · intro a all
    exact joint_separation sf big (fun M mx mr test =>
      all M ⟨mx,mr,parameter_nonzero mx mr sf test⟩)
  intro J inside ε pos
  have disj (i) : ∀ b : B, algebraMap B A b ∈ J i → b = 0 :=
    avoids_constants ⟨r,(inside i).2.1,(inside i).2.2⟩
  have fail (i) : ¬ ∃ (a : A) (p : ι → ℤ), ↑(fun j => (p j : ℚ)) = (a : K).val ∧
      (∀ᶠ j in U, Prime (p j)) ∧ a ∉ B ∧ J i = Ideal.span {a} := by
    rintro ⟨a,_,_,_,_,eq⟩
    have mem : a ∈ J i := by rw [eq]; exact Ideal.mem_span_singleton_self a
    obtain ⟨b,bm,notdiv⟩ := primorial_no_generator (inside i).1 (disj i) rep (inside i).2.1 a mem
    rw [eq,Ideal.mem_span_singleton] at bm
    exact notdiv 1 (one_mem _) one_ne_zero (by simpa using bm)
  obtain ⟨z,nz,le,all⟩ := countable_kernel J (fun i => (inside i).1) fail
    (lt_min pos (half_pos (high big)))
  have zn : z ∉ B := by
    intro h
    have mz := all 0 1
    rw [pow_one] at mz
    exact nz (congrArg Subtype.val (disj 0 ⟨z,h⟩ mz))
  exact ⟨z,nz,high zn,le.trans (min_le_left _ _),all,
    outside nz ((le.trans (min_le_right _ _)).trans_lt (half_lt_self (high big)))⟩

end ArithmeticLine
