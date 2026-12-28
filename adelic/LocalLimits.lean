import Growth

/-!
# What fixed local limits lose

A family of rational numbers converges to one at infinity and
modulo every fixed integer. Yet the corresponding germs generate
the entire field at any divergent scale. The convergence concerns
one place at a time, with no uniform bound on the other primes.
-/

noncomputable section

open Filter Topology Asymptotics NumberField Hyperrat

namespace ArithmeticLine

/-- A fractional linear transformation with an integral parameter.
Here m is any natural number. -/
def nearOne {F : Type} [Field F] (b m : F) : F :=
  1 + b * (1+b*m) / (1 + b*(b*(1+b*m)))

/-- The real error is smaller than 1/b, uniformly in m. -/
theorem real_error (b m : ℕ) (hb : 0 < b) :
    0 < ((nearOne (b : ℚ) (m : ℚ) : ℚ) : ℝ) - 1 ∧
    ((nearOne (b : ℚ) (m : ℚ) : ℚ) : ℝ) - 1 < 1 / (b : ℝ) := by
  unfold nearOne
  push_cast
  rw [add_sub_cancel_left]
  refine ⟨by positivity,?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ (b : ℝ)]
  exact lt_one_add _

/-- The error is b times a unit congruent to one modulo b.
This records more than convergence at each fixed prime. -/
theorem finite_error (b m : ℕ) :
    ∃ r s : ℕ, nearOne (b : ℚ) (m : ℚ) =
      1 + b * (1 + b * (r : ℚ)) / (1 + b * (s : ℚ)) := by
  exact ⟨m,b*(1+b*m),by simp [nearOne]⟩

private theorem extract_b (b : ℚ) (hb : 0 < b) :
    ((nearOne b 0 - 1)⁻¹ - (nearOne b 1 - 1)⁻¹)⁻¹ - 1 = b := by
  have eq : (nearOne b 0 - 1)⁻¹ - (nearOne b 1 - 1)⁻¹ = (1+b)⁻¹ := by
    simp only [nearOne, add_sub_cancel_left, inv_div,mul_zero,mul_one,add_zero]
    field_simp
    ring
  rw [eq,inv_inv,add_sub_cancel_left]

private theorem extract_m (b m : ℚ) (hb : 0 < b) (hm : 0 ≤ m) :
    (((nearOne b m - 1)⁻¹ - b)⁻¹ / b - 1) / b = m := by
  have eq : (nearOne b m - 1)⁻¹ - b = (b*(1+b*m))⁻¹ := by
    simp only [nearOne,add_sub_cancel_left,inv_div]
    field_simp
    ring
  rw [eq,inv_inv,mul_div_cancel_left₀ _ hb.ne',add_sub_cancel_left,mul_div_cancel_left₀ _ hb.ne']

variable {I : Type} {U : Ultrafilter I} {L : U.Scale}
  {B M : Hyperrat L} {b m : I → ℕ}

theorem nearOne_terms (hb : ↑(fun i => (b i : ℚ)) = B.1) (hm : ↑(fun i => (m i : ℚ)) = M.1) :
    ↑(fun i => nearOne (b i : ℚ) (m i : ℚ)) = (nearOne B M).1 := by
  change nearOne (↑(fun i => (b i : ℚ)) : (↑U : Filter I).Germ ℚ)
    (↑(fun i => (m i : ℚ))) = nearOne B.1 M.1
  rw [hb,hm]

/-- Recover the parameter from two elements of the subfield. -/
private theorem parameter (R : Subfield (Hyperrat L)) (hb : ↑(fun i => (b i : ℚ)) = B.1)
    (pos : ∀ᶠ i in U, 0 < b i) (z : nearOne B 0 ∈ R) (o : nearOne B 1 ∈ R) :
    B ∈ R := by
  let e (t : Hyperrat L) := nearOne B t
  have eq : ((e 0-1)⁻¹ - (e 1-1)⁻¹)⁻¹ - 1 = B := by
    refine (Hyperrat.eq_iff (x := fun i => ((nearOne (b i : ℚ) 0-1)⁻¹ -
      (nearOne (b i : ℚ) 1-1)⁻¹)⁻¹ - 1) ?_ hb).mpr ?_
    · change ((nearOne (↑(fun i => (b i : ℚ)) : (↑U : Filter I).Germ ℚ) 0-1)⁻¹ -
        (nearOne (↑(fun i => (b i : ℚ)) : (↑U : Filter I).Germ ℚ) 1-1)⁻¹)⁻¹ - 1 =
        ((nearOne B.1 0-1)⁻¹ - (nearOne B.1 1-1)⁻¹)⁻¹ - 1
      rw [hb]
    filter_upwards [pos] with i hi
    exact extract_b _ (by exact_mod_cast hi)
  rw [← eq]
  exact R.sub_mem (R.inv_mem (R.sub_mem (R.inv_mem (R.sub_mem z R.one_mem))
    (R.inv_mem (R.sub_mem o R.one_mem)))) R.one_mem

private theorem payload (R : Subfield (Hyperrat L)) (hb : ↑(fun i => (b i : ℚ)) = B.1)
    (pos : ∀ᶠ i in U, 0 < b i) (hm : ↑(fun i => (m i : ℚ)) = M.1)
    (mem : B ∈ R) (h : nearOne B M ∈ R) : M ∈ R := by
  have eq : (((nearOne B M-1)⁻¹ - B)⁻¹ / B - 1) / B = M := by
    refine (Hyperrat.eq_iff (x := fun i => (((nearOne (b i : ℚ) (m i : ℚ)-1)⁻¹ -
      (b i : ℚ))⁻¹ / b i - 1) / b i) ?_ hm).mpr ?_
    · let t : (↑U : Filter I).Germ ℚ := ↑(fun i => (b i : ℚ))
      let n : (↑U : Filter I).Germ ℚ := ↑(fun i => (m i : ℚ))
      change (((nearOne t n-1)⁻¹ - t)⁻¹ / t - 1) / t =
        (((nearOne B.1 M.1-1)⁻¹ - B.1)⁻¹ / B.1 - 1) / B.1
      unfold t n
      rw [hb,hm]
    filter_upwards [pos] with i hi
    exact extract_m _ _ (by exact_mod_cast hi) (by positivity)
  rw [← eq]
  exact R.div_mem (R.sub_mem (R.div_mem (R.inv_mem (R.sub_mem
    (R.inv_mem (R.sub_mem h R.one_mem)) mem)) mem) R.one_mem) mem

/-- At infinity the representatives tend to one. Modulo each fixed
positive integer d, their denominators are units and their residues
are one. The sets of exceptional indices may depend on d. -/
def sameLimits (L : U.Scale) : Set (Hyperrat L) :=
  {a | ∃ x : I → ℚ, ↑x = a.1 ∧ Tendsto (fun i => (x i : ℝ)) U (𝓝 1) ∧
    ∀ d : ℕ, 0 < d → ∀ᶠ i in U, ∃ n r : ℕ, x i = 1 + d * (n : ℚ) / (1 + d * (r : ℚ))}

theorem nearOne_mem (hb : ↑(fun i => (b i : ℚ)) = B.1) (hm : ↑(fun i => (m i : ℚ)) = M.1)
    (high : Tendsto b U atTop) (div : ∀ d : ℕ, 0 < d → ∀ᶠ i in U, d ∣ b i) :
    nearOne B M ∈ sameLimits L := by
  refine ⟨_,nearOne_terms hb hm,?_,?_⟩
  · have small := (tendsto_natCast_atTop_atTop.comp high).const_div_atTop (1 : ℝ)
    refine Metric.tendsto_nhds.mpr fun ε pos => ?_
    filter_upwards [high.eventually (eventually_gt_atTop 0), small.eventually_lt_const pos]
      with i hi he
    have h := real_error (b i) (m i) hi
    rw [Real.dist_eq, abs_of_pos h.1]
    exact h.2.trans he
  intro d hd
  filter_upwards [div d hd] with i hi
  obtain ⟨c,hc⟩ := hi
  refine ⟨c*(1+b i*m i),c*(b i*(1+b i*m i)),?_⟩
  simp [nearOne,hc,mul_assoc]

/-- The two values at 0 and 1 recover b. The remaining values
recover all natural numbers in the field, then all fractions. -/
theorem generate_of_parameter (hb : ↑(fun i => (b i : ℚ)) = B.1)
    (high : Tendsto b U atTop) (R : Subfield (Hyperrat L))
    (mem : ∀ (a : Hyperrat L) (n : I → ℕ), ↑(fun i => (n i : ℚ)) = a.1 → nearOne B a ∈ R) :
    R = ⊤ := by
  have pos : ∀ᶠ i in U, 0 < b i := high.eventually (eventually_gt_atTop 0)
  have base := parameter R hb pos (mem 0 (fun _ => 0) (by simp; rfl))
    (mem 1 (fun _ => 1) (by simp; rfl))
  have nat (a : Hyperrat L) (n : I → ℕ) (hn : ↑(fun i => (n i : ℚ)) = a.1) :
      a ∈ R := payload R hb pos hn base (mem a n hn)
  have ints (a : Hyperrat L) (ha : a ∈ integers L) : a ∈ R := by
    obtain ⟨n,hn : ↑(fun i => (n i : ℚ)) = a.1⟩ := ha
    rcases Ultrafilter.eventually_or.mp
        (show ∀ᶠ i in U, 0 ≤ n i ∨ n i ≤ 0 from .of_forall fun _ => le_total _ _) with h|h
    · refine nat a (fun i => (n i).toNat) ((Germ.coe_eq.mpr ?_).trans hn)
      filter_upwards [h] with i hi
      exact_mod_cast Int.toNat_of_nonneg hi
    have neg : -a ∈ R := by
      refine nat (-a) (fun i => (-n i).toNat) ?_
      change _ = -a.1
      rw [← hn, ← Germ.coe_neg, Germ.coe_eq]
      filter_upwards [h] with i hi
      simp only [Pi.neg_apply]
      exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hi)
    simpa using R.neg_mem neg
  apply top_unique
  intro a _
  have h := R.div_mem (ints (den a*a) den_mul_mem) (ints (den a) den_mem_integers)
  rwa [mul_div_cancel_left₀ _ den_ne_zero] at h

/-- A parameter that grows to infinity more slowly in logarithmic
height than the scale. It belongs to every fixed congruence ideal
eventually. -/
theorem small_parameter (L : U.Scale) : ∃ (B : Hyperrat L) (b : I → ℕ),
    ↑(fun i => (b i : ℚ)) = B.1 ∧ B ∈ smallHeightField L ∧ Tendsto b U atTop ∧
    ∀ d : ℕ, 0 < d → ∀ᶠ i in U, d ∣ b i := by
  let n (i : I) := Nat.findGreatest (fun m => (m.factorial : ℝ) ≤ L.1 i) ⌊L.1 i⌋₊
  have high : Tendsto n U atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [L.2.eventually_ge_atTop (m : ℝ),
      L.2.eventually_ge_atTop m.factorial] with i hi hj
    exact Nat.le_findGreatest (Nat.le_floor hi) hj
  let b (i) := (n i).factorial
  have bd : (fun i => absLogHeight₁ (b i : ℚ)) =o[U] L.1 := by
    refine IsBigO.trans_isLittleO (absLogHeight₁_isBigO ?_)
      (Real.isLittleO_log_id_atTop.comp_tendsto L.2)
    filter_upwards [L.2.eventually_ge_atTop 1] with i hi
    have le : (b i : ℝ) ≤ L.1 i :=
      Nat.findGreatest_spec (P := fun m => (m.factorial : ℝ) ≤ L.1 i)
        (Nat.zero_le _) (by simpa using hi)
    rw [absLogHeight₁_natCast]
    exact Real.log_le_log (by unfold b; positivity) le
  let B : Hyperrat L := ⟨fun i => (b i : ℚ), fun i => (b i : ℚ),bd.isBigO,rfl⟩
  refine ⟨B,b,rfl,(mem_smallHeightField_iff_isLittleO (x := fun i => (b i : ℚ))
    (a := B) rfl).mpr bd,tendsto_atTop_mono (fun i => Nat.self_le_factorial (n i)) high,?_⟩
  intro d hd
  exact (high.eventually_ge_atTop d).mono fun _ hi => Nat.dvd_factorial hd hi

/-- At every divergent scale the germs with these fixed local limits
generate the whole field, even over the prime field. -/
theorem generate (L : U.Scale) : Subfield.closure (sameLimits L) = ⊤ := by
  obtain ⟨B,b,hb,_,high,div⟩ := small_parameter L
  exact generate_of_parameter hb high _ fun _ _ hm =>
    Subfield.subset_closure (nearOne_mem hb hm high div)



/-- For every model and scale, some slope has the fixed local limits
of one and admits an arbitrary infinitesimal displacement. -/
theorem local_motion {K : Type} [Field K] [NumberField K] (A : AdelicModel K) (L : U.Scale) :
    ∃ u ∈ sameLimits L, (¬ (fun i => graphHeight A (term u i)) =o[U] L.1) ∧
      ∀ w, ∃ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D u = w := by
  have ex : ∃ u ∈ sameLimits L, u ∉ smallHeightField L := by
    by_contra! all
    have sub : Subfield.closure (sameLimits L) ≤ (smallHeightField L).toSubfield :=
      Subfield.closure_le.mpr fun x hx => all x hx
    rw [generate] at sub
    obtain ⟨u,hu⟩ := nonconstant L
    exact hu (sub (Subfield.mem_top u))
  obtain ⟨u,local',hu⟩ := ex
  have gr := mt (constants_iff A (u := u) coe_term).mpr hu
  exact ⟨u,local',gr,prescribe A coe_term gr⟩

end ArithmeticLine
