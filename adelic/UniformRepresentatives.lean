import MovingEvaluation
import FiniteInterpolation

/-!
# Limits of finite interpolation problems

A fit on each finite sample need not come from a common
interpolant. A uniform degree bound allows passage to a
single sequence of interpolants with error tending to zero.
-/

noncomputable section
open ParabolicBundle RankModule LimitBundleFiltration WeightCone BundleFiltration
  CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal

namespace JetGeometry
variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {X : Type*} [CatZeroCone X] [WeightCone K M X] {D : ℝ}
  {v : ℕ → OnePoint K → M.Filtration} {U : ℕ → Set (OnePoint K)}

private theorem fit_scales (P : ℕ → ℝ → Prop)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in hyperfilter ℕ, P n ε) :
    ∃ δ : ℕ → ℝ, Tendsto δ (hyperfilter ℕ) (𝓝 0) ∧ ∀ᶠ n in hyperfilter ℕ, P n (δ n) := by
  classical
  let t := fun j : ℕ => 1 / ((j:ℝ) + 1)
  let Q := fun n j => P n (t j)
  let k := fun n => Nat.findGreatest (Q n) n
  have ok (j : ℕ) : ∀ᶠ n in hyperfilter ℕ, Q n j := small (t j) (by unfold t; positivity)
  have big : Tendsto k (hyperfilter ℕ) atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [ok j, Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with n hn le
    exact Nat.le_findGreatest le hn
  refine ⟨fun n => t (k n),tendsto_one_div_add_atTop_nhds_zero_nat.comp big,?_⟩
  filter_upwards [ok 0] with n hn
  exact Nat.findGreatest_spec n.zero_le hn

/-- At each stage all finite samples may use different
interpolants. The conclusion uses one interpolant per stage.
Any positive scales from a weight cone are permitted. -/
theorem uniform_representatives (inf : ∀ n, (U n).Infinite)
    (fits : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in hyperfilter ℕ, ∀ S : Finset (OnePoint K),
      (S : Set (OnePoint K)) ⊆ U n → ∃ x : BundleFiltration M, x.HasFiniteDegreeSteps ∧
        x.quotientDegree / scale X n ≤ D + ε ∧
          ∀ s ∈ S, dist (x.map (Subbundle.fibre s)) (v n s) ≤ ε) :
    ∃ (x : ℕ → BundleFiltration M) (b e : ℕ → ℝ),
      Tendsto b (hyperfilter ℕ) (𝓝 D) ∧ Tendsto e (hyperfilter ℕ) (𝓝 0) ∧
        (∀ n, (x n).HasFiniteDegreeSteps ∧ (x n).quotientDegree / scale X n ≤ b n) ∧
        ∀ᶠ n in hyperfilter ℕ, ∀ s ∈ U n, dist ((x n).map (Subbundle.fibre s)) (v n s) ≤ e n := by
  classical
  let P := fun n (ε : ℝ) => ∃ x : BundleFiltration M, x.HasFiniteDegreeSteps ∧
    x.quotientDegree / scale X n ≤ D + ε ∧
      ∀ s ∈ U n, dist (x.map (Subbundle.fibre s)) (v n s) ≤ 10 * ε
  have small (ε : ℝ) (pos : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, P n ε := by
    filter_upwards [fits ε pos] with n fit
    have q : (0:ℝ) < scale X n := by exact_mod_cast scale_pos X n
    obtain ⟨x,hx,dx,near⟩ := finite_to_uniform (v n) (inf n) pos
      (D := (D+ε) * scale X n) (fun S sub => by
        obtain ⟨y,hy,dy,good⟩ := fit S sub
        exact ⟨y,hy,(div_le_iff₀ q).mp dy,good⟩)
    exact ⟨x,hx,(div_le_iff₀ q).mpr dx,near⟩
  obtain ⟨δ,lim,possible⟩ := fit_scales P small
  have any (n) : ∃ x : BundleFiltration M, x.HasFiniteDegreeSteps ∧
      (P n (δ n) → x.quotientDegree / scale X n ≤ D + δ n ∧
        ∀ s ∈ U n, dist (x.map (Subbundle.fibre s)) (v n s) ≤ 10 * δ n) := by
    by_cases h : P n (δ n)
    · obtain ⟨x,hx,good⟩ := h
      exact ⟨x,hx,fun _ => good⟩
    have zero := RealFiltration.stepsIn_zero (𝒟 := (Subbundle.finiteDegree M :
      Set (Subbundle M))) Subbundle.top_mem_finiteDegree Subbundle.bot_mem
    have finite : (0 : BundleFiltration M).IsFinite :=
      (RealFiltration.stepsIn_zero (𝒟 := ({⊤,⊥} : Set (Subbundle M))) (by simp) (by simp)).isFinite
        (by simp)
    exact ⟨0,⟨finite,zero⟩,fun h' => (h h').elim⟩
  choose x hx cond using any
  let b := fun n => max (D + δ n) ((x n).quotientDegree / scale X n)
  have tends : Tendsto b (hyperfilter ℕ) (𝓝 D) := by
    have bound : Tendsto (fun n => D + δ n) (hyperfilter ℕ) (𝓝 D) := by
      simpa only [add_zero] using lim.const_add D
    refine bound.congr' ?_
    filter_upwards [possible] with n hn
    exact (max_eq_left (cond n hn).1).symm
  refine ⟨x,b,fun n => 10 * δ n,tends,?_,fun n => ⟨hx n,le_max_right ..⟩,?_⟩
  · simpa only [mul_zero] using lim.const_mul 10
  exact possible.mono fun n hn => (cond n hn).2

end JetGeometry
