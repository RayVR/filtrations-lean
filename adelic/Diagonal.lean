import Radical

/-!
# A countable chain of divisors with a common height bound

If a sequence of nonzero integer germs is increasing for divisibility
and the logarithmic rates lie below C, then there is a nonzero
common multiple with logarithmic rate at most C.
-/

noncomputable section

open Hyperrat Filter Real Asymptotics

namespace ArithmeticLine

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)

/-- Choose an integer at each index from the longest available prefix.
The rate bound keeps the diagonal in the same ring. -/
theorem bounded_multiple (f : ℕ → integers L) (nz : ∀ n, f n ≠ 0)
    (chain : ∀ m n : ℕ, m ≤ n → f m ∣ f n)
    {C : ℝ} (bounded : ∀ n, log (growthRate (f n : Hyperrat L)) < C) :
    ∃ x : A, x ≠ 0 ∧ log (growthRate (x : K)) ≤ C ∧ ∀ n, f n ∣ x := by
  classical
  have rep (n : ℕ) : ∃ z : ι → ℤ, ↑(fun i => (z i : ℚ)) = (f n : K).val := (f n).2
  choose z hz using rep
  let P (i : ι) (n : ℕ) := z n i ≠ 0 ∧ log |(z n i : ℝ)| ≤ C*L.val i ∧
    ∀ m ≤ n, z m i ∣ z n i
  have holds (n : ℕ) : ∀ᶠ i in U, P i n := by
    have high := (normalized_log (hz n) (nz n)).eventually_lt_const (bounded n)
    have finite : ∀ᶠ i in U, ∀ m ∈ Set.Iic n, z m i ∣ z n i :=
      (Set.finite_Iic n).eventually_all.mpr fun m hm =>
        (integer_dvd_iff (hz m) (hz n)).mp (chain m n hm)
    have ne : (f n : K) ≠ 0 := fun e => nz n (Subtype.ext e)
    filter_upwards [finite,high,L.eventually_pos,(ne_zero_iff (hz n)).mp ne] with i hs h pos nn
    exact ⟨by exact_mod_cast nn,((div_lt_iff₀ pos).mp h).le,hs⟩
  let k (i : ι) := Nat.findGreatest (P i) ⌊L.val i⌋₊
  have top : Tendsto k U atTop := tendsto_atTop.mpr fun n => by
    filter_upwards [holds n,L.2.eventually_ge_atTop n] with i hi large
    exact Nat.le_findGreatest (Nat.le_floor large) hi
  have diag : ∀ᶠ i in U, P i (k i) :=
    (holds 0).mono fun i h => Nat.findGreatest_spec (P := P i) (Nat.zero_le _) h
  let t (i : ι) := z (k i) i
  have one : ↑(fun _ : ι => (1 : ℚ)) = (1 : K).val := rfl
  obtain ⟨a,ha,ea⟩ := exists_mem_integers_coe_eq (x := fun i => (t i : ℚ))
    (.of_forall fun _ => isIntegral_intCast _) one
    ((isBigO_refl L.val (U : Filter ι)).const_mul_left C) (by
      filter_upwards [diag] with i hi
      have ne : (t i : ℝ) ≠ 0 := by exact_mod_cast (show t i ≠ 0 from hi.1)
      rw [Rat.cast_intCast,Rat.cast_one,abs_one,mul_one,← Real.log_le_iff_le_exp (abs_pos.mpr ne)]
      exact hi.2.1)
  have an : a ≠ 0 := (ne_zero_iff ea).mpr (diag.mono fun i h => Int.cast_ne_zero.mpr h.1)
  have nz' : (⟨a,ha⟩ : A) ≠ 0 := fun e => an (congrArg Subtype.val e)
  refine ⟨⟨a,ha⟩,nz',?_,fun n => ?_⟩
  · apply le_of_tendsto (normalized_log (n := t) ea nz')
    filter_upwards [diag,L.eventually_pos] with i hi pos
    exact (div_le_iff₀ pos).mpr hi.2.1
  apply (integer_dvd_iff (n := t) (hz n) ea).mpr
  filter_upwards [diag,top.eventually_ge_atTop n] with i hi big
  exact hi.2.2 n big

end ArithmeticLine
