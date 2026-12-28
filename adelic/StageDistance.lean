import ExcessIntersection

/-!
# The distance at one stage

The fibre distance tends to the full distance outside finite
sets of points. This holds for all bundle filtrations at a
single stage. Passage to an ultralimit changes the quantifiers.
-/

noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {K : Type} [Field K] {M : RankModule K} [Infinite K]

private theorem extend_dist {X Y I : Type*} [MetricSpace X] [MetricSpace Y] {L : Filter I}
    (f : I → X → Y) (short : ∀ i a b, dist (f i a) (f i b) ≤ dist a b)
    {T : Set X} (dense : Dense T)
    (limit : ∀ a ∈ T, ∀ b ∈ T, Tendsto (fun i => dist (f i a) (f i b)) L (𝓝 (dist a b)))
    (x y : X) : Tendsto (fun i => dist (f i x) (f i y)) L (𝓝 (dist x y)) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  obtain ⟨a,ha,ax⟩ := Metric.mem_closure_iff.mp (dense x) (ε/5) (by positivity)
  obtain ⟨b,hb,by'⟩ := Metric.mem_closure_iff.mp (dense y) (ε/5) (by positivity)
  filter_upwards [(limit a ha b hb).eventually_const_lt (show dist a b - ε/5 < dist a b by
    linarith)] with i close
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (short i x y))]
  have one := dist_triangle x a y
  have two := dist_triangle a b y
  rw [dist_comm b y] at two
  have three := dist_triangle (f i a) (f i x) (f i b)
  rw [dist_comm (f i a) (f i x)] at three
  have four := dist_triangle (f i x) (f i y) (f i b)
  linarith only [one,two,three,four,short i x a,short i y b,ax,by',close]

/-- The total rank gained by the meets of two subbundles is finite. -/
theorem summable_excess {x y : Subbundle M} (hx : x ∈ finiteDegree M) (hy : y ∈ finiteDegree M) :
    Summable (fun s : OnePoint K => val (fibre s x ⊓ fibre s y) - val (x ⊓ y)) := by
  refine summable_of_sum_le (fun s => sub_nonneg.mpr ?_) (excess_intersection hx hy)
  exact (MetricLatticeHom.val_map (fibre s) _).symm.trans_le
    (val_mono ((fibre s).monotone'.map_inf_le x y))

/-- The specialization of a pair of subbundles loses arbitrarily
little distance outside a finite set, even for unbounded degrees. -/
theorem subbundle_distance (x y : Subbundle M) :
    Tendsto (fun s => dist (fibre s x) (fibre s y)) cofinite (𝓝 (dist x y)) := by
  apply extend_dist (fun s a => fibre s a)
    (fun s a b => by simpa using (fibre s).lipschitzWith.dist_le_mul a b)
    dense_finiteDegree _ x y
  intro a ha b hb
  simpa only [dist_eq_val_add_sub,MetricLatticeHom.val_map,sub_zero,sub_add_cancel,
    zero_add] using
    (tendsto_const_nhds (x := val a + val b)).sub
      ((((summable_excess ha hb).tendsto_cofinite_zero).add_const (val (a ⊓ b))).const_mul 2)

theorem subbundle_meet (x y : Subbundle M) :
    Tendsto (fun s => val (fibre s x ⊓ fibre s y)) cofinite (𝓝 (val (x ⊓ y))) := by
  have lim := ((tendsto_const_nhds (x := val x + val y)).sub (subbundle_distance x y)).div_const 2
  simpa only [dist_eq_val_add_sub,MetricLatticeHom.val_map,sub_sub_cancel,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using lim

private theorem lovasz_limit {x : BundleFiltration M} (hx : x.IsFinite)
    (f : OnePoint K → Subbundle M → ℝ) (g : Subbundle M → ℝ)
    (h : ∀ b, Tendsto (fun s => f s b) cofinite (𝓝 (g b))) :
    Tendsto (fun s => lovasz (f s) x) cofinite (𝓝 (lovasz g x)) :=
  (hx.continuous_lovasz.tendsto g).comp (tendsto_pi_nhds.mpr h)

private theorem finite_inner {x y : BundleFiltration M} (hx : x.IsFinite) (hy : y.IsFinite) :
    Tendsto (fun s => ⟪x.map (fibre s),y.map (fibre s)⟫) cofinite (𝓝 ⟪x,y⟫) := by
  simp only [inner_eq_lovasz_lovasz,lovasz_map]
  exact lovasz_limit hx (fun s a => lovasz (fun b => val (fibre s a ⊓ fibre s b)) y)
    (fun a => lovasz (fun b => val (a ⊓ b)) y) (fun a =>
      lovasz_limit hy (fun s b => val (fibre s a ⊓ fibre s b))
        (fun b => val (a ⊓ b)) (subbundle_meet a))

/-- For any two bundle filtrations the original distance is the
cofinite limit of the fibre distances. -/
theorem stage_distance (x y : BundleFiltration M) :
    Tendsto (fun s => dist (x.map (fibre s)) (y.map (fibre s))) cofinite (𝓝 (dist x y)) := by
  refine extend_dist (fun s (a : BundleFiltration M) => a.map (fibre s))
    (fun s => RealFiltration.dist_map_le (fibre s))
    dense_isFinite ?_ x y
  intro a ha b hb
  have sq : Tendsto (fun s => dist (a.map (fibre s)) (b.map (fibre s)) ^ 2) cofinite
      (𝓝 (dist a b ^ 2)) := by
    simp only [CatZeroCone.dist_sq_eq,RealFiltration.norm_map]
    exact tendsto_const_nhds.sub ((finite_inner ha hb).const_mul 2)
  simpa only [Real.sqrt_sq dist_nonneg] using sq.sqrt

end JetGeometry
