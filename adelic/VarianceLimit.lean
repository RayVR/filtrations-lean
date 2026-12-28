import NormalBlocks

/-!
# A limit for empirical variances

A single subsequence suffices for all Laplace parameters.
The first moment bound prevents loss of probability at infinity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
  {u v : ℝ}


/-- The real characteristic function of a centered normal with variance v. -/
def factor (t : ℝ) (v : ℝ≥0) : ℝ := exp (-(t^2 * v / 2))

theorem factor_bound (t : ℝ) (v : ℝ≥0) : ‖factor t v‖ ≤ 1 := by
  rw [factor,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

theorem factor_continuous (t : ℝ) : Continuous (factor t) := by
  unfold factor
  fun_prop

theorem variance_limit (V : ℕ → Ω → ℝ≥0) (meas : ∀ n, Measurable (V n))
    (int : ∀ n, Integrable (fun ω => (V n ω:ℝ)) P)
    (c : ℝ) (bound : ∀ n, (∫ ω, (V n ω:ℝ) ∂P) ≤ c) :
    ∃ (ρ : ProbabilityMeasure ℝ≥0) (s : ℕ → ℕ), StrictMono s ∧
      ∀ t : ℝ, Tendsto (fun k => ∫ ω, factor t (V (s k) ω) ∂P)
        atTop (𝓝 (∫ v, factor t v ∂ρ)) := by
  let p : ProbabilityMeasure Ω := ⟨P,inferInstance⟩
  let v (n) := p.map (V n)
  have tight : IsTightMeasureSet {μ : Measure ℝ≥0 | ∃ a ∈ Set.range v, (a : Measure ℝ≥0) = μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε pos
    by_cases top : ε = ∞
    · exact ⟨∅,isCompact_empty,fun _ _ => top ▸ le_top⟩
    have ep := ENNReal.toReal_pos pos.ne' top
    let R : ℝ≥0 := ⟨(|c|+1)/ε.toReal,by positivity⟩
    have rp : 0 < (R:ℝ) := by change 0 < (|c|+1)/ε.toReal; positivity
    refine ⟨Set.Icc 0 R,isCompact_Icc,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    rw [show v n = p.map (V n) from rfl,
      p.map_apply' (meas n).aemeasurable measurableSet_Icc.compl]
    let S := (V n) ⁻¹' (Set.Icc 0 R)ᶜ
    change P S ≤ ε
    rw [← ENNReal.ofReal_toReal (measure_ne_top P S),ENNReal.ofReal_le_iff_le_toReal top]
    have sub : S ⊆ {ω | (R:ℝ) ≤ (V n ω:ℝ)} := by
      intro ω h
      have gt : R < V n ω := lt_of_not_ge fun le => h ⟨(V n ω).coe_nonneg,le⟩
      exact (NNReal.coe_lt_coe.mpr gt).le
    have le := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => (V n ω).coe_nonneg) (int n) R
    change P.real S ≤ ε.toReal
    apply le_of_mul_le_mul_left _ rp
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono sub) rp.le
      _ ≤ c := le.trans (bound n)
      _ ≤ (R:ℝ) * ε.toReal := by
        change c ≤ (|c|+1)/ε.toReal * ε.toReal
        rw [div_mul_cancel₀ _ ep.ne']
        linarith [le_abs_self c]
  obtain ⟨ρ,_,s,hs,lim⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq
    (x := v) fun n => subset_closure (Set.mem_range_self n)
  refine ⟨ρ,s,hs,fun t => ?_⟩
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (factor t)
    (factor_continuous t) 1 (factor_bound t)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim) f
  apply h.congr
  intro k
  change (∫ z, factor t z ∂(p.map (V (s k)))) = _
  rw [ProbabilityMeasure.toMeasure_map,integral_map (meas _).aemeasurable
    (factor_continuous t).measurable.aestronglyMeasurable]
  rfl

end HeightGeometry.Mixture
