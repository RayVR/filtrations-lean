import SplitHeightLower

/-!
# Exact normalized heights on a single orbit

When log n divided by k! converges to a, the height is
at most a times the dimension lost in the intersection.
A pointwise lower bound gives equality.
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

variable (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
local notation "f" => (splitEquiv h (fun k => (n k : F))
  (fun k => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn k))))
local notation "z₀" => (ofConst (hyperfilter ℕ) (indicator C) : X)
local notation "u" => (ofConst (hyperfilter ℕ) (indicator (C ⊓ D)) : X)
local notation "v" => (ofConst (hyperfilter ℕ) (indicator (C ⊔ D)) : X)

theorem indicator_defined (hc : IsDefinableFrom X.steps C) :
    (indicator C).StepsIn {U | IsDefinableFrom X.steps U} := by
  intro a
  rw [step_indicator]
  change IsDefinableFrom X.steps _
  split_ifs
  · exact .top
  · exact hc
  exact .bot

theorem indicator_zero_height (hc : IsDefinableFrom X.steps C) : HeightLE z₀ 0 := by
  intro Λ
  simpa using (lipschitzHeight_ofConst (Λ := Λ) (indicator_defined hc)).le

private theorem indicator_finite (C : X.M.Sub Unit) : (indicator C).IsFinite := by
  apply StepsIn.isFinite (𝒟 := {⊤,C,⊥}) _ (by simp)
  intro a
  rw [step_indicator]
  split_ifs <;> simp

private theorem indicator_radius (C : X.M.Sub Unit) : (indicator C).IsBounded 1 := by
  refine ⟨const_le_iff.mpr (by norm_num [step_indicator]),le_const_iff.mpr ?_⟩
  intro a ha
  simp [step_indicator,not_le.mpr ha,not_le.mpr (zero_lt_one.trans ha)]

theorem indicator_height_bound (price : ℕ → ℝ) (Y : ℕ → X.M.Sub Unit)
    (defined : ∀ k, IsDefinableFrom X.steps (Y k)) {x : X}
    (rep : Represents (fun k => indicator (Y k)) x) {a r E : ℝ}
    (bound : ∀ k, -X.boxDeg 0 (Y k) ≤ price k * r + E)
    (rate : Tendsto (fun k => price k / k.factorial) (hyperfilter ℕ) (𝓝 a)) :
    HeightLE x (a * r) := by
  let w := fun k : ℕ => (k.factorial : ℝ≥0) • indicator (Y k)
  have cost (k) : X.height (w k) / k.factorial ^ 2 ≤
      price k / k.factorial * r + E / k.factorial := by
    have step : X.height (indicator (Y k)) = -X.boxDeg 0 (Y k) := by
      rw [AdelicModel.height,lovasz_indicator,X.boxDeg_bot,sub_zero]
    rw [show X.height (w k) = (k.factorial : ℝ) * X.height (indicator (Y k)) from
      (X.height_smul _ _).trans (by rw [NNReal.coe_natCast]),step,sq,mul_div_mul_left _
        _ (by positivity : (k.factorial : ℝ) ≠ 0)]
    rw [div_mul_eq_mul_div,← add_div]
    exact div_le_div_of_nonneg_right (bound k) (by positivity)
  have witness {d : ℝ} (lt : a*r < d) : (x,d) ∈ heightWitnesses X := by
    refine mem_heightWitnesses_of_represents (y := w) (R := 1)
      (by simpa [w,NeZero.ne] using rep) (fun _ => (indicator_finite _).smul _)
      (fun k => ?_) (fun k => (indicator_defined (defined k)).smul .top .bot _) ?_
    · simpa only [NNReal.coe_natCast] using
        (indicator_radius (Y k)).smul (k.factorial : ℝ≥0)
    have lim := (rate.mul_const r).add (tendsto_factorial_hyperfilter.const_div_atTop E)
    rw [add_zero] at lim
    filter_upwards [lim.eventually_lt_const lt] with k hk
    exact (cost k).trans hk.le
  intro Λ
  rw [mul_zero,add_zero]
  refine le_of_forall_gt_imp_ge_of_dense fun ε lt => ?_
  simpa using lipschitzHeight_le_of_mem (Λ := Λ) (T := 0) (witness lt)

include ha hc hd h in
theorem split_height_upper {a : ℝ}
    (rate : Tendsto (fun k => Real.log (n k) / k.factorial) (hyperfilter ℕ) (𝓝 a)) :
    HeightLE (f z₀) (a * (dim C - dim (C ⊓ D))) := by
  let Y := fun k => (splitScale h (n k : F) (Nat.cast_ne_zero.mpr (hn k).ne')).app C
  obtain ⟨E,upper⟩ := split_upper ha hc hd h
  exact indicator_height_bound (fun k => Real.log (n k)) Y (fun k => (upper _ (hn k)).1)
    (splitEquiv_indicator h _ _ C) (E := E) (fun k => (upper _ (hn k)).2) rate

include ha hc hd h g in
theorem split_height_exact {a B : ℝ} (pos : 0 ≤ a)
    (lower : ∀ k : ℕ, a * k.factorial ≤ Real.log (n k))
    (upper : ∀ k : ℕ, Real.log (n k) ≤ a * k.factorial + B) (b : ℝ) :
    HeightLE (f z₀) b ↔ a * (dim C - dim (C ⊓ D)) ≤ b := by
  constructor
  · intro hy
    have le := split_height_lower ha hc hd h g n hn pos (.of_forall lower) hy
    rwa [split_score h n hn] at le
  intro le Λ
  have rate : Tendsto (fun k => Real.log (n k) / k.factorial) (hyperfilter ℕ) (𝓝 a) := by
    have lim := (tendsto_factorial_hyperfilter.const_div_atTop B).const_add a
    rw [add_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun k => (le_div_iff₀ (by positivity)).mpr (lower k)) fun k => ?_
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    exact upper k
  have hx := split_height_upper ha hc hd h n hn rate Λ
  simpa using hx.trans (show _ ≤ b from by simpa using le)

end JetGeometry
