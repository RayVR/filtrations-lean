import Sums
import Growth
import Mathlib.RingTheory.Radical.NatInt

/-!
# The radical of a sum of powers

Consider one plus a sum of powers of fixed positive integers.
If products of the bases distinguish the exponent vectors, then
the log radical divided by the exponent tends to the logarithm
of the largest base. The proof uses the short tangent theorem.
-/

noncomputable section

open Filter Topology TensorProduct Asymptotics NumberField UniqueFactorizationMonoid Set Hyperrat
open scoped NNReal

namespace ArithmeticLine

variable {σ : Type} [Fintype σ] [DecidableEq σ] {U : Ultrafilter ℕ} {L : U.Scale}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)
local notation "B" => (lowIntegers L)
local notation "E" => (smallHeightField L)

/-- The sequence p^n has growth rate p at scale n. -/
private theorem power_germ (s : ∀ n, L.val n = n) (p : ℕ) (hp : 0 < p) :
    ∃ a : A, ↑(fun n : ℕ => ((p^n : ℕ) : ℚ)) = (a : K).val ∧
      a ≠ 0 ∧ (growthRate (a : K) : ℝ) = p := by
  let f (n : ℕ) := ((p^n : ℕ) : ℚ)
  have height : (fun n => absLogHeight₁ (f n)) =O[U] L.val := by
    refine ((isBigO_refl L.val (U : Filter ℕ)).const_mul_left (Real.log p)).congr' ?_ .rfl
    exact .of_forall fun n => by
      change Real.log p * L.val n = absLogHeight₁ ((p^n : ℕ) : ℚ)
      rw [s]
      rw [absLogHeight₁_natCast,Nat.cast_pow,Real.log_pow,mul_comm]
  let a : K := ⟨f,f,height,rfl⟩
  have ha : a ∈ integers L :=
    (mem_integers_iff (a := a) (x := f) rfl).mpr (.of_forall fun _ => isIntegral_natCast _)
  have ne : a ≠ 0 := (ne_zero_iff (x := f) rfl).mpr (.of_forall fun n => by unfold f; positivity)
  refine ⟨⟨a,ha⟩,rfl,fun e => ne (congrArg Subtype.val e),?_⟩
  apply tendsto_nhds_unique (tendsto_growthRate (a := a) (x := f) rfl)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [L.eventually_pos] with n hn
  rw [s] at hn
  rw [s,show (f n : ℝ) = (p : ℝ)^n from by unfold f; norm_cast,
    abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)^n),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ (p : ℝ)),mul_inv_cancel₀ hn.ne',Real.rpow_one]

/-- All prime factors of the terms divide the fixed number p.
The sequence need not be a unit in the whole ring. -/
private theorem power_avoids {p : ℕ} (hp : 0 < p) {a : integers L}
    (ha : ↑(fun n : ℕ => ((p^n : ℕ) : ℚ)) = (a : Hyperrat L).val) (ne : a ≠ 0)
    {M : Ideal A} (mx : M.IsMaximal)
    (disj : ∀ b : B, algebraMap B A b ∈ M → b = 0)
    (test : ∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) : a ∉ M := by
  have hn : ↑(fun n : ℕ => (((p^n : ℕ) : ℤ) : ℚ)) = (a : K).val := by simpa using ha
  obtain ⟨r,hr⟩ := radical_germ hn ne
  have hc : ↑(fun _ : ℕ => ((p : ℤ) : ℚ)) = ((p : A) : K).val := by simp
  have d : r ∣ (p : A) := by
    refine (integer_dvd_iff (m := fun n => radical ((p^n : ℕ) : ℤ))
      (n := fun _ => (p : ℤ)) hr hc).mpr (.of_forall fun n => ?_)
    apply (exists_dvd_pow_iff_radical_dvd (by positivity : ((p^n : ℕ) : ℤ) ≠ 0)).mp
    exact ⟨n,by simp⟩
  intro mem
  have covers := (radical_by_fibres hn ne hr 1).mp
    ⟨p,natCast_mem _ _,Nat.cast_ne_zero.mpr hp.ne',by simpa using d⟩
  exact mx.isPrime.one_notMem (covers M mx disj mem test)

variable {p : σ → ℕ}

omit [DecidableEq σ] in
/-- Multiplicative independence of the bases separates monomials
in the signed power sequences. -/
private theorem power_free (sep : Function.Injective fun e : σ → ℕ => ∏ i, p i ^ e i)
    {a : σ → integers L} (ne : ∀ i, a i ≠ 0)
    (rates : ∀ i, (growthRate (a i : K) : ℝ) = p i) :
    AlgebraicIndependent E (fun i => -(a i : K)) := by
  apply independent_of_products _ (fun j => neg_ne_zero.mpr (fun h => ne j (Subtype.ext h)))
  intro d e eq
  have prod (m : σ →₀ ℕ) : (∏ i ∈ m.support, (growthRate (-(a i : K)) : ℝ) ^ m i) =
      ((∏ i, p i ^ m i : ℕ) : ℝ) := by
    simp only [growthRate.map_neg,rates,Nat.cast_prod,Nat.cast_pow]
    exact m.prod_fintype (fun i n => (p i : ℝ) ^ n) (fun _ => pow_zero _)
  have h : (fun i => d i) = fun i => e i := sep (Nat.cast_injective (R := ℝ)
    ((prod d).symm.trans (eq.trans (prod e))))
  exact DFunLike.ext _ _ fun i => congrFun h i

omit [DecidableEq σ] in
private theorem distinct_prime_products (prime : ∀ i, (p i).Prime) (inj : Function.Injective p) :
    Function.Injective fun e : σ → ℕ => ∏ i, p i ^ e i := by
  classical
  have coeff (e : σ → ℕ) (i : σ) : (∏ j, p j ^ e j).factorization (p i) = e i := by
    rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (prime j).ne_zero)]
    simp [Nat.Prime.factorization_pow (prime _),Finsupp.single_apply,inj.eq_iff]
  intro d e eq
  funext i
  exact (coeff d i).symm.trans
    ((congrArg (fun z : ℕ => z.factorization (p i)) eq).trans (coeff e i))

private theorem along_scale (s : ∀ n, L.val n = n) (pos : ∀ i, 0 < p i)
    (sep : Function.Injective fun e : σ → ℕ => ∏ i, p i ^ e i)
    (k : σ) (largest : ∀ i, p i ≤ p k) :
    Tendsto (fun n : ℕ =>
      Real.log ((radical (1 + ∑ i, p i ^ n : ℕ) : ℕ) : ℝ) / n)
      U (𝓝 (Real.log (p k))) := by
  choose a ha ne rate using fun i => power_germ s (p i) (pos i)
  let z : integers L := 1 + ∑ j, a j
  let m (n : ℕ) := 1 + ∑ j, p j ^ n
  have e : (z : Hyperrat L) = 1 + ∑ j, (a j : Hyperrat L) :=
    congrArg (fun x : Hyperrat L => 1+x) (AddSubmonoidClass.coe_finsetSum a Finset.univ)
  have hz : ↑(fun n => ((m n : ℤ) : ℚ)) = (z : Hyperrat L).val := by
    have t : ↑(fun n : ℕ => ∑ j, ((p j ^ n : ℕ) : ℚ)) =
        (∑ j, (a j : Hyperrat L)).val :=
      coe_sum (y := fun j n => ((p j ^ n : ℕ) : ℚ)) ha
    rw [e]
    simp only [Int.cast_natCast]
    simp only [m,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
    change 1 + (↑(fun n : ℕ => ∑ j, ((p j ^ n : ℕ) : ℚ)) :
      Filter.Germ (U : Filter ℕ) ℚ) = 1 + (∑ j, (a j : Hyperrat L)).val
    rw [t]
  have nz : z ≠ 0 := by
    have h : (z : Hyperrat L) ≠ 0 := (ne_zero_iff hz).mpr
      (.of_forall fun n => by unfold m; positivity)
    exact fun e => h (congrArg Subtype.val e)
  obtain ⟨r,hr⟩ := radical_germ hz nz
  have nr : r ≠ 0 := by
    have h : (r : Hyperrat L) ≠ 0 := (ne_zero_iff hr).mpr
      (.of_forall fun _ => Int.cast_ne_zero.mpr radical_ne_zero)
    exact fun e => h (congrArg Subtype.val e)
  have eq : z + ∑ i, -a i = 1 := by simp [z,Finset.sum_neg_distrib]
  have nf (j) : -a j ≠ 0 := neg_ne_zero.mpr (ne j)
  have free := power_free sep ne rate
  have le : growthRate (-(a k : Hyperrat L)) ≤ growthRate (r : Hyperrat L) := by
    refine unit_sum_bound (k := smallHeightField L) (f := fun j => -a j)
      le_rfl hz nz hr nf eq free ?_ k
    intro M mx disj test j hm
    exact power_avoids (pos j) (ha j) (ne j) mx disj test (by simpa using M.neg_mem hm)
  rw [growthRate.map_neg] at le
  have dz : r ∣ z := (integer_dvd_iff (m := fun n => radical (m n : ℤ)) hr hz).mpr
    (.of_forall fun _ => radical_dvd_self)
  have ub : growthRate (z : Hyperrat L) ≤ growthRate (a k : Hyperrat L) := by
    rw [e]
    apply growthRate.map_add_le
    · rw [map_one]
      exact one_le_growthRate_of_mem_integers (a k).2 (fun e => ne k (Subtype.ext e))
    apply growthRate.map_sum_le
    intro i _
    apply NNReal.coe_le_coe.mp
    rw [rate,rate]
    exact_mod_cast largest i
  have re : growthRate (r : Hyperrat L) = growthRate (a k : Hyperrat L) :=
    le_antisymm ((growth_dvd dz nz).trans ub) le
  have t := normalized_log (n := fun n => radical (m n : ℤ)) hr nr
  rw [re,rate] at t
  simp only [Int.radical_natCast,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),s] at t
  exact t

/-- The logarithmic radical of one plus a sum of powers grows at the
rate of the largest base, provided the bases are multiplicatively independent. -/
theorem power_sum_limit (pos : ∀ i, 0 < p i)
    (sep : Function.Injective fun e : σ → ℕ => ∏ i, p i ^ e i)
    (k : σ) (largest : ∀ i, p i ≤ p k) :
    Tendsto (fun n : ℕ =>
      Real.log ((radical (1 + ∑ i, p i ^ n : ℕ) : ℕ) : ℝ) / n)
      atTop (𝓝 (Real.log (p k))) := by
  rw [Filter.tendsto_iff_ultrafilter]
  intro U cofinal
  let L : U.Scale := ⟨fun n => n, tendsto_natCast_atTop_atTop.mono_left cofinal⟩
  exact along_scale (L := L) (fun _ => rfl) pos sep k largest

/-- Distinct primes always meet the independence hypothesis. -/
theorem prime_sum_limit (prime : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (k : σ) (largest : ∀ i, p i ≤ p k) :
    Tendsto (fun n : ℕ => Real.log ((radical (1 + ∑ i, p i ^ n : ℕ) : ℕ) : ℝ) / n)
      atTop (𝓝 (Real.log (p k))) :=
  power_sum_limit (fun i => (prime i).pos) (distinct_prime_products prime inj) k largest

end ArithmeticLine
