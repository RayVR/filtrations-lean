import CongruentRates

/-!
# The range of height under changes of variables

All nonnegative finite heights occur. Faster growth
takes the same point outside the closure of all
points of finite height.
-/

noncomputable section
open NumberField ValuedModule RankModule MetricLattice RealFiltration CatZeroCone
  CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {A C D : X.M.Sub Unit}
variable (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D) (h : IsCompl A D) (g : IsCompl A C)
local notation "z₀" => (ofConst (hyperfilter ℕ) (indicator C) : X)

include ha hc hd h g in
theorem every_split_height (diff : C ≠ D) {d : ℝ} (pos : 0 ≤ d) :
    ∃ (t : ℕ → F) (ht : ∀ k, t k ≠ 0),
      (∃ m : ℕ → ℕ, ∀ k, t k = 1 + k.factorial * (m k : F)) ∧
      ∀ b : ℝ, HeightLE (splitEquiv h t ht z₀) b ↔ d ≤ b := by
  have width := interval_width h g diff
  let a := d / (dim C - dim (C ⊓ D))
  have a0 : 0 ≤ a := div_nonneg pos width.le
  obtain ⟨n,hn,cong,lower,B,upper⟩ := congruent_linear a0
  choose m hm using cong
  refine ⟨fun k => n k,fun k => Nat.cast_ne_zero.mpr (hn k).ne',
    ⟨m,fun k => by simp only [hm k,Nat.cast_add,Nat.cast_mul,Nat.cast_one]⟩,fun b => ?_⟩
  rw [split_height_exact ha hc hd h g n hn a0 lower upper,div_mul_cancel₀ _ width.ne']

include ha hc hd h g in
theorem unbounded_split_height (diff : C ≠ D) :
    ∃ (t : ℕ → F) (ht : ∀ k, t k ≠ 0),
      (∃ m : ℕ → ℕ, ∀ k, t k = 1 + k.factorial * (m k : F)) ∧
      splitEquiv h t ht z₀ ∉ closure {x : X | ∃ b, HeightLE x b} := by
  obtain ⟨n,hn,cong,lower,_⟩ := congruent_exponents (fun k => (k.factorial : ℝ) * k.factorial)
    zero_lt_one (fun k => mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.factorial_pos k : (1 : ℝ) ≤ k.factorial) (by positivity))
  let f := splitEquiv h (fun k => (n k : F))
    (fun k => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn k)))
  let u := (ofConst (hyperfilter ℕ) (indicator (C ⊓ D)) : X)
  let v := (ofConst (hyperfilter ℕ) (indicator (C ⊔ D)) : X)
  let score (y : X) := 2 * ⟪f z₀,y⟫ - ⟪u,y⟫ - ⟪v,y⟫
  have bound : {x : X | ∃ b, HeightLE x b} ⊆ {y | score y ≤ 0} := by
    rintro y ⟨b,hy⟩
    change score y ≤ 0
    by_contra! pos
    obtain ⟨m,hm⟩ := exists_nat_gt (b / score y)
    have rate : ∀ᶠ k in hyperfilter ℕ, (m : ℝ) * k.factorial ≤ Real.log (n k) := by
      filter_upwards [tendsto_factorial_hyperfilter.eventually (eventually_ge_atTop (m : ℝ))]
        with k hk
      exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans (lower k)
    exact (not_lt.mpr (split_height_lower ha hc hd h g n hn (by positivity) rate hy))
      ((div_lt_iff₀ pos).mp hm)
  choose m hm using cong
  refine ⟨fun k => n k,fun k => Nat.cast_ne_zero.mpr (hn k).ne',
    ⟨m,fun k => by simp only [hm k,Nat.cast_add,Nat.cast_mul,Nat.cast_one]⟩,fun mem => ?_⟩
  have le : score (f z₀) ≤ 0 :=
    closure_minimal bound (isClosed_le (by unfold score; fun_prop) continuous_const) mem
  unfold score at le
  rw [split_score h n hn] at le
  exact (interval_width h g diff).not_ge le

end JetGeometry
