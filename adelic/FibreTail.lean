import New.Foundations.Sections.BundleFiltration

/-!
# What one fibre tells about all large jumps

The distance to the truncation is the same on every fibre
and on the original filtration. Thus one point controls the
error made by restricting a comparison to a bounded interval.
-/

noncomputable section
open ParabolicBundle RankModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone MeasureTheory IsSortingLattice
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {x y : BundleFiltration M} {R : ℝ≥0}

theorem cut_short {L : Type*} [CompleteMetricLattice L] (u v : RealFiltration L) (R : ℝ≥0) :
    dist (u.truncate R) (v.truncate R) ≤ dist u v := by
  grw [truncate,truncate,dist_sup_le,dist_inf_le]
  simp

theorem cut_steps (hx : x.HasFiniteDegreeSteps) (R : ℝ≥0) :
    HasFiniteDegreeSteps (x.truncate R) := by
  obtain ⟨D,fin,top,bot,h⟩ := hx.isFinite.exists_stepsIn
  exact ⟨(h.truncate top bot R).isFinite fin,
    hx.stepsIn.truncate top_mem_finiteDegree bot_mem R⟩

theorem cut_degree (hx : x.HasFiniteDegreeSteps) (R : ℝ≥0) :
    BundleFiltration.quotientDegree (x.truncate R) ≤ x.quotientDegree := by
  refine integral_mono ((cut_steps hx R).isFinite.integrable_sub Subbundle.quotientDegree)
    (hx.isFinite.integrable_sub _) fun a => sub_le_sub ?_ le_rfl
  have pos : 0 ≤ (x.step a).quotientDegree := Real.iSup_nonneg fun _ => sectionDeficit_nonneg _
  rw [step_truncate]
  split_ifs <;> simp [pos]

theorem cut_fibre (x : BundleFiltration M) (s : OnePoint K) (R : ℝ≥0) :
    (x.truncate R).map (fibre s) = (x.map (fibre s)).truncate R := by
  refine RealFiltration.ext fun a => ?_
  rw [step_map,step_truncate,step_truncate,step_map]
  split_ifs
  exacts [(fibre s).map_top',rfl,(fibre s).map_bot']

/-- The loss on truncation can be read at any one point. -/
theorem fibre_tail (x : BundleFiltration M) (s : OnePoint K) (R : ℝ≥0) :
    dist x (x.truncate R) = dist (x.map (fibre s)) ((x.map (fibre s)).truncate R) := by
  have tails (a : ℝ) : tail (x.map (fibre s)).step a = tail x.step a := by
    simp only [tail_eq,step_map,← (fibre s).map_top',MetricLatticeHom.val_map]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    (by simp only [dist_truncate_sq_eq_integral,tails])

theorem cut_error (x : BundleFiltration M) (s : OnePoint K) (v : M.Filtration) (R : ℝ≥0) :
    dist x (x.truncate R) ≤ 2 * dist (x.map (fibre s)) v + dist v (v.truncate R) := by
  rw [fibre_tail x s]
  let u := x.map (fibre s)
  have h := dist_triangle u v (u.truncate R)
  have g := dist_triangle v (v.truncate R) (u.truncate R)
  rw [dist_comm (v.truncate R)] at g
  change dist u (u.truncate R) ≤ 2 * dist u v + _
  linarith only [h,g,cut_short u v R]

end JetGeometry
