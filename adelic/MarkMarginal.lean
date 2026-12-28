import MarkPenalty

/-!
# Recovery of local degree by one extra mark

The local degree lies below the increment of half the squared
norm. The error is at most half the squared norm of the new
weight. The error vanishes after rescaling a growing sample.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
  {A : FiltrationCone F}

theorem marginal_bounds (μ : I ⊕ Unit ↪ OnePoint F) (z : I → A) (u : A) :
    let h := hnFiltration (Function.Embedding.inl.trans μ) z
    let g := hnFiltration μ (Sum.elim z fun _ => u)
    let L := localParabolicDegree (μ (.inr ())) u h
    0 ≤ ‖g‖^2 - ‖h‖^2 - 2 * L ∧ ‖g‖^2 - ‖h‖^2 - 2 * L ≤ ‖u‖^2 := by
  intro h g L
  constructor
  · have grad := isGradientOn_hnFiltration (Function.Embedding.inl.trans μ) z
    have low : ‖h‖^2 ≤ parabolicDegree (Function.Embedding.inl.trans μ) z h := grad.norm_sq_le
    have hi : parabolicDegree (Function.Embedding.inl.trans μ) z h + L ≤ ⟪h,g⟫ := by
      have test := parabolicDegree_le_inner_hnFiltration μ (Sum.elim z fun _ => u) grad.mem
      simpa [L,h,g,parabolicDegree,sub_add_eq_add_sub] using test
    linarith only [low,hi,dist_sq_eq h g,sq_nonneg (dist h g)]
  have bound := norm_hnFiltration_sumElim_sq_le μ z fun _ => u
  simp only [Fintype.sum_unique] at bound
  change ‖g‖^2 ≤ ‖h‖^2 + 2 * L + ‖u‖^2 at bound
  linarith only [bound]

/-- The limiting filtration needs no degree bound. The
approximants must use marks distinct from the test point. -/
theorem marginal_limit {ι : Type} {l : Filter ι} {J : ι → Type} [∀ i, Fintype (J i)]
    {X : LimitBundleFiltration A} {s : OnePoint F}
    (μ : ∀ i, J i ⊕ Unit ↪ OnePoint F) (at_s : ∀ i, μ i (.inr ()) = s)
    (z : ∀ i, J i → A) (u : A) {c : ι → ℝ≥0}
    (tiny : Tendsto c l (𝓝 0))
    (approx : Tendsto (fun i => c i • hnFiltration (Function.Embedding.inl.trans (μ i)) (z i))
      l (𝓝 X)) :
    Tendsto (fun i => (c i : ℝ) / 2 *
      (‖hnFiltration (μ i) (Sum.elim (z i) fun _ => u)‖^2 -
        ‖hnFiltration (Function.Embedding.inl.trans (μ i)) (z i)‖^2))
      l (𝓝 (localParabolicDegree s u X)) := by
  have lim := ((continuous_localParabolicDegree s u).tendsto _).comp approx
  have err : Tendsto (fun i => (c i : ℝ) / 2 * ‖u‖^2) l (𝓝 0) := by
    simpa using ((NNReal.tendsto_coe.mpr tiny).div_const 2).mul_const (‖u‖^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lim
    (by simpa only [add_zero] using lim.add err) (fun i => ?_) (fun i => ?_)
  · have a := (marginal_bounds (μ i) (z i) u).1
    rw [at_s] at a
    rw [Function.comp_apply,localParabolicDegree_smul_right]
    linarith only [mul_nonneg (c i).coe_nonneg a]
  have a := (marginal_bounds (μ i) (z i) u).2
  rw [at_s] at a
  simp only [Function.comp_apply,localParabolicDegree_smul_right]
  linarith only [mul_le_mul_of_nonneg_left a (c i).coe_nonneg]

end JetGeometry
