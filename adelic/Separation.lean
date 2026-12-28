import Diagonal
import PrimeFactors

/-!
# Separation at a maximal ideal of the integer ring

The intersection of all positive powers of a maximal ideal is zero
exactly when a single sequence of primes of positive log rate
generates the ideal. Each other maximal ideal has a nonzero element
of infinite order. All the finite layers still have dimension one.
-/

noncomputable section

open Hyperrat Filter Real Finset
open scoped NNReal

namespace ArithmeticLine

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)
local notation "B" => (lowIntegers L)
variable {M : Ideal (integers L)}

private theorem rate_one_le {x : integers L} (ne : x ≠ 0) :
    1 ≤ (growthRate (x : Hyperrat L) : ℝ) :=
  NNReal.one_le_coe.mpr (one_le_growthRate_of_mem_integers x.2 (fun e => ne (Subtype.ext e)))

/-- When the ideal has no prime generator of positive rate, each
power contains nonzero integers of arbitrarily small log rate. -/
private theorem small_in_power (mx : M.IsMaximal)
    (fail : ¬ ∃ (a : A) (p : ι → ℤ), ↑(fun i => (p i : ℚ)) = (a : K).val ∧
      (∀ᶠ i in U, Prime (p i)) ∧ a ∉ B ∧ M = Ideal.span {a})
    (k : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ y ∈ M^k, y ≠ (0 : A) ∧ log (growthRate (y : K)) ≤ ε := by
  let l (x : A) := log (growthRate (x : K))
  have step (x : A) (hx : x ∈ M) (ne : x ≠ 0) :
      ∃ y ∈ M, y ≠ (0 : A) ∧ 3*l y ≤ 2*l x := by
    by_cases has : ∃ a ∈ M, ∃ p : ι → ℤ, ↑(fun i => (p i : ℚ)) = (a : K).val ∧
        ∀ᶠ i in U, Prime (p i)
    · obtain ⟨a,ma,p,pa,prime⟩ := has
      have low : a ∈ B := by
        by_contra big
        exact fail ⟨a,p,pa,prime,big,prime_generator mx ma pa prime⟩
      have na := (prime_germ pa prime).ne_zero
      have h : (a : K) ∈ smallHeightField L := low
      have rate := le_antisymm (NNReal.coe_le_one.mpr h.2) (rate_one_le na)
      refine ⟨a,ma,na,?_⟩
      unfold l
      rw [rate,Real.log_one,mul_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (rate_one_le ne))
    obtain ⟨y,hy,ny,_,le⟩ := smaller_factor mx
      (fun a ma p pa hp => has ⟨a,ma,p,pa,hp⟩) hx ne
    exact ⟨y,hy,ny,le⟩
  obtain ⟨a,ha,na⟩ := nonzero_member mx
  have find (n : ℕ) : ∃ y ∈ M, y ≠ (0 : A) ∧ l y ≤ (2/3)^n*l a := by
    induction n with
    | zero => exact ⟨a,ha,na,by simp⟩
    | succ n ih =>
      obtain ⟨x,hx,nx,lx⟩ := ih
      obtain ⟨y,hy,ny,ly⟩ := step x hx nx
      refine ⟨y,hy,ny,?_⟩
      rw [pow_succ]
      linarith
  have limit := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3)
    (by norm_num)).mul_const (l a)).const_mul (k : ℝ)
  obtain ⟨n,hn⟩ := (limit.eventually_lt_const (by simpa using pos :
    (k : ℝ) * (0*l a) < ε)).exists
  obtain ⟨z,hz,nz,lz⟩ := find n
  refine ⟨z^k,Ideal.pow_mem_pow hz k,pow_ne_zero k nz,?_⟩
  rw [Subring.coe_pow,map_pow,NNReal.coe_pow,log_pow]
  exact (mul_le_mul_of_nonneg_left lz (Nat.cast_nonneg k)).trans hn.le

/-- With no positive-rate prime generator among the countably
many ideals, all orders at all of them miss a common nonzero
integer. Its log rate can be as small as prescribed. -/
theorem countable_kernel (J : ℕ → Ideal (integers L)) (mx : ∀ i, (J i).IsMaximal)
    (fail : ∀ i, ¬ ∃ (a : A) (p : ι → ℤ), ↑(fun j => (p j : ℚ)) = (a : K).val ∧
      (∀ᶠ j in U, Prime (p j)) ∧ a ∉ B ∧ J i = Ideal.span {a})
    {ε : ℝ} (pos : 0 < ε) :
    ∃ z : A, z ≠ 0 ∧ log (growthRate (z : K)) ≤ ε ∧
      ∀ i n : ℕ, z ∈ (J i)^n := by
  let w (m : ℕ) := ε*(1/2)^m
  have positive (m) : 0 < w m := by unfold w; positivity
  choose d hd nz size using fun m => small_in_power (mx (Nat.unpair m).1)
    (fail _) (Nat.unpair m).2 (positive (m+1))
  let f (n : ℕ) := ∏ i ∈ range n, d i
  have fn (n : ℕ) : f n ≠ 0 := prod_ne_zero_iff.mpr fun i _ => nz i
  have budget (n : ℕ) : log (growthRate (f n : K)) + w n ≤ ε := by
    induction n with
    | zero => simp [f,w]
    | succ n ih =>
      have n₁ := zero_lt_one.trans_le (rate_one_le (fn n))
      have n₂ := zero_lt_one.trans_le (rate_one_le (nz n))
      have add : f (n+1) = f n * d n := prod_range_succ d n
      rw [add,Subring.coe_mul,map_mul,NNReal.coe_mul,Real.log_mul n₁.ne' n₂.ne']
      have half : w (n+1) + w (n+1) = w n := by unfold w; rw [pow_succ]; ring
      linarith [size n]
  have bd (n : ℕ) : log (growthRate (f n : K)) < ε :=
    (lt_add_of_pos_right _ (positive n)).trans_le (budget n)
  obtain ⟨z,zn,lz,all⟩ := bounded_multiple f fn
    (fun m n le => prod_dvd_prod_of_subset _ _ d (range_mono le)) bd
  refine ⟨z,zn,lz,fun i n => ?_⟩
  have div : d (Nat.pair i n) ∣ f (Nat.pair i n + 1) :=
    dvd_prod_of_mem d (mem_range.mpr (Nat.lt_succ_self _))
  have mem := hd (Nat.pair i n)
  rw [Nat.unpair_pair] at mem
  exact ((J i)^n : Ideal A).mem_of_dvd (div.trans (all _)) mem

/-- Powers of a principal ideal with positive log rate separate
the members of the integer ring. -/
theorem separated_positive {p : integers L} (big : p ∉ lowIntegers L)
    {x : integers L} (all : ∀ n : ℕ, x ∈ (Ideal.span {p} : Ideal A)^n) : x = 0 := by
  have lt : 1 < (growthRate (p : K) : ℝ) := by
    by_contra! h
    exact big (show (p : K) ∈ smallHeightField L from
      ⟨integers_le_smallDenominatorRing p.2,NNReal.coe_le_one.mp h⟩)
  have pos := Real.log_pos lt
  by_contra nz
  obtain ⟨n,hn⟩ := exists_nat_gt (log (growthRate (x : K)) / log (growthRate (p : K)))
  have d := all n
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at d
  have h := NNReal.coe_le_coe.mpr (growth_dvd d nz)
  rw [Subring.coe_pow,map_pow,NNReal.coe_pow] at h
  have b := Real.log_le_log (pow_pos (zero_lt_one.trans lt) n) h
  rw [log_pow] at b
  exact b.not_gt ((div_lt_iff₀ pos).mp hn)

/-- All finite orders determine an integer germ at M exactly
for single sequences of primes of positive normalized log size. -/
theorem separated_iff (mx : M.IsMaximal) :
    (∀ x : A, (∀ n : ℕ, x ∈ M^n) → x = 0) ↔
    ∃ (a : A) (p : ι → ℤ), ↑(fun i => (p i : ℚ)) = (a : K).val ∧
      (∀ᶠ i in U, Prime (p i)) ∧ a ∉ B ∧ M = Ideal.span {a} := by
  constructor
  · intro sep
    by_contra fail
    obtain ⟨z,zn,_,all⟩ := countable_kernel (fun _ => M) (fun _ => mx) (fun _ => fail)
      (show (0 : ℝ) < 1 from one_pos)
    exact zn (sep z (all 0))
  rintro ⟨a,p,_,_,big,rfl⟩ x all
  exact separated_positive big all

end ArithmeticLine
