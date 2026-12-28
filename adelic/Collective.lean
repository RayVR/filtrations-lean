import Radical
import BalancedFactors
import Mathlib.RingTheory.Radical.NatInt

/-!
# A normal differential supported on many small primes

Take the product of the primes up to the scale. It is squarefree,
and its log height is comparable to the scale. Every sequence
of individual prime factors has sublinear log height.
-/

noncomputable section

open Filter Topology Asymptotics NumberField Set Hyperrat UniqueFactorizationMonoid Real TensorProduct

namespace ArithmeticLine

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale}
local notation "A" => (integers L)
local notation "B" => (lowIntegers L)
local notation "K" => (Hyperrat L)

open Chebyshev in
private theorem primorial_lower (L : U.Scale) :
    ∀ᶠ i in U, (log 2 / 4) * L.val i ≤ log (primorial ⌊L.val i⌋₊) := by
  have pos : 0 < log 2 := log_pos one_lt_two
  have err := (isLittleO_psi_sub_theta_id.comp_tendsto L.2).bound
    (show 0 < log 2 / 4 by positivity)
  filter_upwards [L.2.eventually_ge_atTop 8,err] with i hi ei
  have floor : L.val i - 1 ≤ (⌊L.val i⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
  have big : 7 ≤ ⌊L.val i⌋₊ := Nat.le_floor (by norm_num; linarith)
  have p := psi_ge_of_seven_le big
  rw [← psi_eq_psi_coe_floor] at p
  change ‖psi (L.val i) - theta (L.val i)‖ ≤ (log 2 / 4) * ‖L.val i‖ at ei
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ L.val i)] at ei
  have e := (le_norm_self _).trans ei
  rw [← theta_eq_log_primorial]
  nlinarith [mul_le_mul_of_nonneg_right floor pos.le]

variable (L) in
/-- The primorial up to the scale has positive height at that scale. -/
theorem primorial_germ :
    ∃ r : A, ↑(fun i => ((primorial ⌊L.val i⌋₊ : ℕ) : ℚ)) = (r : K).val ∧
      Squarefree r ∧ r ∉ B := by
  let f (i) : ℚ := primorial ⌊L.val i⌋₊
  have height : (fun i => absLogHeight₁ (f i)) =O[U] L.val := by
    refine (absLogHeight₁_isBigO (δ := fun i => log 4 * L.val i) ?_).trans
      ((isBigO_refl _ _).const_mul_left _)
    filter_upwards [L.eventually_pos] with i pos
    unfold f
    rw [absLogHeight₁_natCast,← Chebyshev.theta_eq_log_primorial]
    exact Chebyshev.theta_le_log4_mul_x pos.le
  let r : Hyperrat L := ⟨f,f,height,rfl⟩
  have ri : r ∈ integers L := (mem_integers_iff (a := r) (x := f) rfl).mpr
    (.of_forall fun _ => isIntegral_natCast _)
  let R : integers L := ⟨r,ri⟩
  have rep : ↑(fun i => (((primorial ⌊L.val i⌋₊ : ℕ) : ℤ) : ℚ)) = (R : Hyperrat L).val := by
    simp only [Int.cast_natCast]
    rfl
  refine ⟨R,rfl,integer_squarefree (n := fun i => (primorial ⌊L.val i⌋₊ : ℤ)) rep ?_,?_⟩
  · refine .of_forall fun i => ?_
    have eq (m : ℕ) : radical (primorial m : ℤ) = (primorial m : ℤ) := by
      rw [Int.radical_natCast,Nat.radical_eq_prod_primeFactors,primeFactors_primorial,
        ← primorial_eq_prod_primesLE]
    exact eq _ ▸ (squarefree_radical (a := (primorial ⌊L.val i⌋₊ : ℤ)))
  intro small
  have low : r ∈ smallHeightField L := small
  have tiny := eventually_abs_lt_exp (a := r) (x := f) rfl low.2
    (show 0 < log 2 / 4 from div_pos (log_pos one_lt_two) (by norm_num))
  obtain ⟨i,le,lt⟩ := ((primorial_lower L).and tiny).exists
  have p : 0 < (primorial ⌊L.val i⌋₊ : ℝ) := by exact_mod_cast primorial_pos _
  simp only [f,Rat.cast_natCast,abs_of_pos p] at lt
  exact ((Real.log_lt_iff_lt_exp p).mpr lt).not_ge le

variable {r d x y : integers L} {m n : ι → ℤ}

private theorem rate_le_of_terms (hm : ↑(fun i => (m i : ℚ)) = (x : Hyperrat L).val)
    (hn : ↑(fun i => (n i : ℚ)) = (y : Hyperrat L).val)
    (le : ∀ᶠ i in U, |m i| ≤ (⌊L.val i⌋₊ : ℤ) * |n i|) :
    growthRate (x : K) ≤ growthRate (y : K) := by
  have little : (fun i => log (L.val i)) =o[U] L.val :=
    Real.isLittleO_log_id_atTop.comp_tendsto L.2
  have h := mul_growthRate_le hm hn little (by norm_num : (0 : NNReal) < 1)
  rw [one_mul] at h
  apply h
  filter_upwards [le,L.eventually_pos] with i hi pos
  simp only [NNReal.coe_one,log_one,zero_mul,sub_zero,exp_log pos,Rat.cast_intCast]
  have hi' : |(m i : ℝ)| ≤ (⌊L.val i⌋₊ : ℝ) * |(n i : ℝ)| := by exact_mod_cast hi
  exact hi'.trans (mul_le_mul_of_nonneg_right (Nat.floor_le pos.le) (abs_nonneg _))

/-- Every divisor of the primorial splits into two factors with equal growth. -/
theorem split_equal_growth (rep : ↑(fun i => ((primorial ⌊L.val i⌋₊ : ℕ) : ℚ)) =
      (r : Hyperrat L).val) (hd : d ∣ r) :
    ∃ u v : A, u * v = d ∧ growthRate (u : K) = growthRate (v : K) := by
  have hr : ↑(fun i => (((primorial ⌊L.val i⌋₊ : ℕ) : ℤ) : ℚ)) = (r : K).val := by
    simpa only [Int.cast_natCast] using rep
  have nz : (r : K) ≠ 0 := (ne_zero_iff rep).mpr (.of_forall fun i =>
    Nat.cast_ne_zero.mpr (primorial_ne_zero _))
  have dn : d ≠ 0 := by
    intro e
    rw [e,zero_dvd_iff] at hd
    exact nz (congrArg Subtype.val hd)
  obtain ⟨t,ht : ↑(fun i => (t i : ℚ)) = (d : K).val⟩ := d.2
  have all := (integer_dvd_iff (n := fun i => (primorial ⌊L.val i⌋₊ : ℤ)) ht hr).mp hd
  have ev : ∀ᶠ i in U, ∃ a b : ℤ, a*b = t i ∧ |a| ≤ (⌊L.val i⌋₊ : ℤ) * |b| ∧
      |b| ≤ (⌊L.val i⌋₊ : ℤ) * |a| := by
    filter_upwards [all,L.2.eventually_ge_atTop 1] with i hi lo
    exact primorial_split (Nat.le_floor (by simpa using lo)) hi
  simp only [Filter.skolem] at ev
  obtain ⟨a,b,ev⟩ := ev
  obtain ⟨u,hu⟩ := divisor_germ (m := a) ht dn (ev.mono fun _ h => ⟨_,h.1.symm⟩)
  obtain ⟨v,hv⟩ := divisor_germ (m := b) ht dn
    (ev.mono fun _ h => ⟨_,h.1.symm.trans (mul_comm _ _)⟩)
  refine ⟨u,v,?_,le_antisymm (rate_le_of_terms hu hv (ev.mono fun _ h => h.2.1))
    (rate_le_of_terms hv hu (ev.mono fun _ h => h.2.2))⟩
  apply Subtype.ext
  apply (Hyperrat.eq_iff (coe_mul hu hv) ht).mpr
  filter_upwards [ev] with i hi
  exact_mod_cast hi.1

/-- No single member of this maximal ideal generates it, even
if each divisibility test can use a different low denominator. -/
theorem primorial_no_generator {M : Ideal A} (mx : M.IsMaximal)
    (disj : ∀ b : B, algebraMap B A b ∈ M → b = 0)
    (rep : ↑(fun i => ((primorial ⌊L.val i⌋₊ : ℕ) : ℚ)) = (r : Hyperrat L).val) (mem : r ∈ M)
    (d : A) (hd : d ∈ M) :
    ∃ e ∈ M, ∀ b ∈ B, b ≠ 0 → ¬d ∣ b*e := by
  have := integers_bezout L
  let g := IsBezout.gcd d r
  have gd : g ∣ d := IsBezout.gcd_dvd_left _ _
  have gr : g ∣ r := IsBezout.gcd_dvd_right _ _
  have gm : g ∈ M := by
    obtain ⟨s,t,eq⟩ := IsBezout.gcd_eq_sum d r
    unfold g
    rw [← eq]
    exact M.add_mem (M.mul_mem_left s hd) (M.mul_mem_left t mem)
  have nz : g ≠ 0 := by
    intro e
    rw [e,zero_dvd_iff] at gr
    exact ((ne_zero_iff rep).mpr (.of_forall fun _ => Nat.cast_ne_zero.mpr
      (primorial_ne_zero _))) (congrArg Subtype.val gr)
  obtain ⟨u,v,eq,rate⟩ := split_equal_growth rep gr
  have pick : ∃ a b : A, a ∈ M ∧ a*b = g ∧ growthRate (a : K) = growthRate (b : K) := by
    rcases mx.isPrime.mem_or_mem (eq.symm ▸ gm : u*v ∈ M) with hu | hv
    · exact ⟨u,v,hu,eq,rate⟩
    exact ⟨v,u,hv,(mul_comm _ _).trans eq,rate.symm⟩
  obtain ⟨a,c,ma,ac,eqr⟩ := pick
  have na : a ≠ 0 := by intro z; apply nz; rw [← ac,z,zero_mul]
  refine ⟨a,ma,?_⟩
  intro b hb bn fail
  have h := gd.trans fail
  rw [← ac,mul_comm b,mul_dvd_mul_iff_left na] at h
  have bs : (b : K) ∈ smallHeightField L := hb
  have low : a ∈ B := show (a : K) ∈ smallHeightField L from
    ⟨integers_le_smallDenominatorRing a.2,eqr.trans_le ((growth_dvd h bn).trans bs.2)⟩
  exact na (congrArg Subtype.val (disj ⟨a,low⟩ ma))

variable (L) in
/-- The primorial has a point with a nonzero normal differential
that cannot be represented by one generator, even after localization. -/
theorem collective_point :
    ∃ (r : A) (M : Ideal A),
      ↑(fun i => ((primorial ⌊L.val i⌋₊ : ℕ) : ℚ)) = (r : K).val ∧
      r ∉ B ∧ M.IsMaximal ∧ r ∈ M ∧
      (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A r ≠ 0 ∧
      ∀ d ∈ M, ∃ e ∈ M, ∀ b ∈ B, b ≠ 0 → ¬d ∣ b*e := by
  have := integers_bezout L
  obtain ⟨r,rep,sf,high⟩ := primorial_germ L
  have fail : ¬ ∃ b ∈ B, b ≠ 0 ∧ r ∣ b*(1 : A) := by
    rintro ⟨b,hb,bn,d⟩
    rw [mul_one] at d
    have low : (b : K) ∈ smallHeightField L := hb
    exact high (show (r : K) ∈ smallHeightField L from
      ⟨integers_le_smallDenominatorRing r.2,(growth_dvd d bn).trans low.2⟩)
  obtain ⟨M,mx,mr,_,disj⟩ := separate_squarefree B sf fail
  exact ⟨r,M,rep,high,mx,mr,mt (conormal_test B mx disj mr).mp
    (squarefree_not_mem_sq mx.isPrime sf),primorial_no_generator mx disj rep mr⟩

/-- Every choice of a single prime factor of the primorial
has sublinear height. It occurs in none of the selected maximal ideals. -/
theorem individual_factor {p : ι → ℕ}
    (hx : ↑(fun i => (p i : ℚ)) = (x : Hyperrat L).val)
    (hp : ∀ᶠ i in U, (p i).Prime ∧ p i ∣ primorial ⌊L.val i⌋₊) :
    x ∈ B ∧ ∀ M : Ideal A,
      (∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) → x ∉ M := by
  have low : x ∈ B := by
    change (x : K) ∈ smallHeightField L
    refine ⟨integers_le_smallDenominatorRing x.2,
      growthRate_le_one hx (Real.isLittleO_log_id_atTop.comp_tendsto L.2) ?_⟩
    filter_upwards [hp,L.eventually_pos] with i hi pos
    have mem := hi.1.mem_primeFactors hi.2 (primorial_ne_zero _)
    rw [primeFactors_primorial] at mem
    change |((p i : ℚ) : ℝ)| ≤ exp (log (L.val i))
    rw [Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),exp_log pos]
    exact (Nat.cast_le.mpr (Nat.mem_primesLE.mp mem).1).trans (Nat.floor_le pos.le)
  refine ⟨low,fun M test h => ?_⟩
  have nz := (ne_zero_iff hx).mpr (hp.mono fun i hi => Nat.cast_ne_zero.mpr hi.1.ne_zero)
  exact nz (congrArg (fun b : B => ((b : A) : K)) (avoids_constants test ⟨x,low⟩ h))

end ArithmeticLine
