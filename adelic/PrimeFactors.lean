import BalancedFactors
import Fibres

/-!
# Prime factors and positive rates

An ordinary prime at each index gives a principal maximal ideal.
If a maximal ideal contains no such sequence, each of its nonzero
members has a factor in the ideal of at most two thirds its log rate.
-/

noncomputable section

open Hyperrat Filter Real
open scoped NNReal

namespace ArithmeticLine

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)
variable {M : Ideal (integers L)} {x y : integers L} {m n : ι → ℤ}

/-- A sequence of primes, up to signs, gives a prime element. -/
theorem prime_germ (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val)
    (hp : ∀ᶠ i in U, Prime (n i)) : Prime x := by
  have nz : (x : K) ≠ 0 := (ne_zero_iff hn).mpr
    (hp.mono fun _ h => Int.cast_ne_zero.mpr h.ne_zero)
  refine ⟨fun h => nz (congrArg Subtype.val h),fun unit => ?_,fun a b d => ?_⟩
  · have one : ↑(fun _ : ι => ((1 : ℤ) : ℚ)) = (1 : A).val.val := by
      simp only [Int.cast_one]; rfl
    obtain ⟨i,pri,div⟩ := (hp.and ((integer_dvd_iff (n := fun _ => 1) hn one).mp unit.dvd)).exists
    exact pri.not_dvd_one div
  obtain ⟨u,hu : ↑(fun i => (u i : ℚ)) = (a : K).val⟩ := a.2
  obtain ⟨v,hv : ↑(fun i => (v i : ℚ)) = (b : K).val⟩ := b.2
  have h : ↑(fun i => ((u i * v i : ℤ) : ℚ)) = ((a*b : A) : K).val := by
    simp only [Int.cast_mul]; exact coe_mul hu hv
  rw [integer_dvd_iff hn hu,integer_dvd_iff hn hv,← Ultrafilter.eventually_or]
  filter_upwards [hp,(integer_dvd_iff (n := fun i => u i*v i) hn h).mp d] with i pri di
  exact pri.dvd_or_dvd di

/-- A maximal ideal that contains a prime germ has that single generator. -/
theorem prime_generator (mx : M.IsMaximal) (hx : x ∈ M)
    (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val) (hp : ∀ᶠ i in U, Prime (n i)) :
    M = Ideal.span {x} := by
  have := integers_bezout L
  have px := prime_germ hn hp
  have q := (Ideal.span_singleton_prime px.ne_zero).mpr px
  have mq := squarefree_maximal q px.squarefree (Ideal.mem_span_singleton_self x)
  exact (mq.eq_of_le mx.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem M).mpr hx)).symm

private theorem two_thirds (hm : ↑(fun i => (m i : ℚ)) = (y : Hyperrat L).val)
    (ny : y ≠ 0) (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val)
    (le : ∀ i, |m i|^3 ≤ |n i|^2) :
    3 * log (growthRate (y : K)) ≤ 2 * log (growthRate (x : K)) := by
  have lo : 0 < (growthRate (y : K) : ℝ) :=
    NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_growthRate_of_mem_integers y.2
      (fun e => ny (Subtype.ext e))))
  have h := growthRate_mono (coe_mul (coe_mul hm hm) hm) (coe_mul hn hn)
    (.of_forall fun i => by
      rw [← pow_two,← pow_succ,← pow_two,abs_pow,abs_pow]
      exact_mod_cast le i)
  rw [← pow_two,← pow_succ,← pow_two,map_pow,map_pow] at h
  have e := Real.log_le_log (pow_pos lo 3) (show (growthRate (y : K) : ℝ)^3 ≤
    (growthRate (x : K) : ℝ)^2 by exact_mod_cast h)
  simpa only [log_pow,Nat.cast_ofNat] using e

/-- A maximal ideal with no individual prime has factors of
strictly smaller rate whenever the initial log rate is positive. -/
theorem smaller_factor (mx : M.IsMaximal)
    (none : ∀ a ∈ M, ∀ p : ι → ℤ, ↑(fun i => (p i : ℚ)) = (a : Hyperrat L).val →
      ¬ ∀ᶠ i in U, Prime (p i)) (hx : x ∈ M) (ne : x ≠ 0) :
    ∃ y ∈ M, y ≠ (0 : A) ∧ y ∣ x ∧
      3 * log (growthRate (y : K)) ≤ 2 * log (growthRate (x : K)) := by
  obtain ⟨m,hm : ↑(fun i => (m i : ℚ)) = (x : K).val⟩ := x.2
  choose p u v eq shape ub vb using fun i => thirds_integer (m i)
  obtain ⟨P,hp⟩ := divisor_germ (m := p) hm ne (.of_forall fun i => ⟨_,(eq i).symm⟩)
  have out : P ∉ M := by
    intro pm
    rcases Ultrafilter.eventually_or.mp (.of_forall shape : ∀ᶠ i in U, p i = 1 ∨ Prime (p i))
      with one|prime
    · have h : P = 1 := by
        apply Subtype.ext
        apply (Hyperrat.eq_iff hp (show ↑(fun _ : ι => (1 : ℚ)) = (1 : K).val from rfl)).mpr
        exact one.mono fun _ e => by simp [e]
      exact mx.isPrime.one_notMem (h ▸ pm)
    exact none P pm p hp prime
  have du (i) : u i ∣ m i := by rw [← eq i]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have dv (i) : v i ∣ m i := by rw [← eq i]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨a,ha⟩ := divisor_germ hm ne (.of_forall du)
  obtain ⟨b,hb⟩ := divisor_germ hm ne (.of_forall dv)
  have prod : P*(a*b) = x := by
    apply Subtype.ext
    apply (Hyperrat.eq_iff (coe_mul hp (coe_mul ha hb)) hm).mpr
    exact .of_forall fun i => by exact_mod_cast eq i
  have inner := (mx.isPrime.mem_or_mem (prod.symm ▸ hx : P*(a*b) ∈ M)).resolve_left out
  rcases mx.isPrime.mem_or_mem inner with ma|mb
  · have na : a ≠ 0 := fun z => ne (by rw [← prod,z,zero_mul,mul_zero])
    exact ⟨a,ma,na,(integer_dvd_iff ha hm).mpr (.of_forall du),two_thirds ha na hm ub⟩
  have nb : b ≠ 0 := fun z => ne (by rw [← prod,z,mul_zero,mul_zero])
  exact ⟨b,mb,nb,(integer_dvd_iff hb hm).mpr (.of_forall dv),two_thirds hb nb hm vb⟩

end ArithmeticLine
