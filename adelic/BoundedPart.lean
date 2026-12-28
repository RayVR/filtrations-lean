import Lib.ValuedLattice.RealFiltration.LimitLattice

/-!
# The limit of the truncations

In the ultrapower, truncations need not converge to the initial
point. They always have a limit. Each truncation projects to an
order interval, and the intervals increase. This gives a uniform
Cauchy estimate for the truncations of any one point.
-/

noncomputable section
open RealFiltration CatZeroCone CatZeroCone.Ultralimit IsSortingLattice Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

private theorem interval_bound {X : Type*} [MetricSpace X] [Lattice X] [IsSortingLattice X 2]
    (x : X) {l u z : X} (low : l ≤ z) (high : z ≤ u) :
    dist x (x ⊓ u ⊔ l) ^ 2 + dist (x ⊓ u ⊔ l) z ^ 2 ≤ dist x z ^ 2 := by
  have top := sort x z u u
  rw [inf_eq_left.mpr high,sup_eq_right.mpr high,dist_self,zero_pow (by decide),add_zero] at top
  have bot := sort (x ⊓ u) z l l
  rw [inf_eq_right.mpr low,sup_eq_left.mpr low,dist_self,zero_pow (by decide),add_zero,
    inf_assoc,inf_eq_right.mpr (low.trans high)] at bot
  have d := dist_inf_sq_add_dist_sup_sq x (x ⊓ u ⊔ l)
  have one : x ⊓ (x ⊓ u ⊔ l) = x ⊓ u := by order
  have two : x ⊔ (x ⊓ u ⊔ l) = x ⊔ l := by order
  rw [one,two] at d
  have left : dist (x ⊓ u) x ≤ dist (x ⊔ u) u := by
    simpa [inf_comm,sup_comm,dist_comm] using dist_inf_le_dist_sup u x
  have right : dist x (x ⊔ l) ≤ dist (x ⊓ l) l := by
    simpa using dist_sup_le x x (x ⊓ l) l
  linarith only [top,bot,d,pow_le_pow_left₀ dist_nonneg left 2,pow_le_pow_left₀ dist_nonneg right 2]

variable {L : Type*} [CompleteMetricLattice L]
  (x y : Ultrapower (RealFiltration L)) {R T : ℝ≥0}

private theorem nested_cuts (le : R ≤ T) :
    dist x (x.truncate T) ^ 2 + dist (x.truncate T) (x.truncate R) ^ 2 ≤
      dist x (x.truncate R) ^ 2 := by
  refine interval_bound x ?_ ?_
  · exact (Represents.const _).le (x.represents_out.truncate R) (fun n =>
      ((x.out n).isBounded_truncate R |>.mono (by exact_mod_cast le : (R:ℝ) ≤ T)).1)
  exact (x.represents_out.truncate R).le (.const _) (fun n =>
    ((x.out n).isBounded_truncate R |>.mono (by exact_mod_cast le : (R:ℝ) ≤ T)).2)

/-- Cauchy convergence holds even if some of the squared norm
is carried by jumps whose absolute values tend to infinity. -/
theorem truncations_cauchy : CauchySeq (fun n : ℕ => x.truncate n) := by
  let f := fun n : ℕ => dist x (x.truncate n) ^ 2
  have bound : BddBelow (Set.range f) :=
    ⟨0,Set.forall_mem_range.mpr fun _ => sq_nonneg _⟩
  have gap (m n : ℕ) (le : m ≤ n) :
      dist (x.truncate m) (x.truncate n) ^ 2 ≤ f m - f n := by
    rw [dist_comm,le_sub_iff_add_le']
    exact nested_cuts x (R := m) (T := n) (by exact_mod_cast le)
  have mono : Antitone f := fun m n le => sub_nonneg.mp ((sq_nonneg _).trans (gap m n le))
  have lim := tendsto_atTop_ciInf mono bound
  refine Metric.cauchySeq_iff'.mpr fun ε ep => ?_
  obtain ⟨m,low⟩ := (lim.eventually_lt_const (lt_add_of_pos_left _ (sq_pos_of_pos ep))).exists
  refine ⟨m,fun n le => ?_⟩
  have lt : dist (x.truncate m) (x.truncate n) ^ 2 < ε^2 :=
    (gap m n le).trans_lt (by linarith only [low,ciInf_le bound n])
  exact (sq_lt_sq₀ dist_nonneg ep.le).mp (by simpa only [dist_comm] using lt)

/-- Projection to the part approximable by bounded jumps. -/
def boundedPart : Ultrapower (RealFiltration L) :=
  limUnder atTop (fun n : ℕ => x.truncate n)

theorem tendsto_boundedPart :
    Tendsto (fun n : ℕ => x.truncate n) atTop (𝓝 (boundedPart x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (truncations_cauchy x))

theorem boundedPart_short : dist (boundedPart x) (boundedPart y) ≤ dist x y :=
  le_of_tendsto' ((tendsto_boundedPart x).dist (tendsto_boundedPart y))
    fun _ => Ultralimit.dist_truncate_le ..

@[fun_prop] theorem continuous_boundedPart :
    Continuous (boundedPart (L := L)) := (LipschitzWith.mk_one boundedPart_short).continuous

private theorem successive (le : R ≤ T) : (x.truncate T).truncate R = x.truncate R := by
  refine ((x.represents_out.truncate T).truncate R).unique (x.represents_out.truncate R) fun n =>
    RealFiltration.ext fun a => ?_
  rw [step_truncate,step_truncate,step_truncate]
  have c : (R:ℝ) ≤ T := by exact_mod_cast le
  split_ifs <;> first | rfl | linarith

/-- All finite cutoffs of the limit agree with the original ones. -/
theorem truncate_boundedPart (R : ℝ≥0) : (boundedPart x).truncate R = x.truncate R := by
  have cont : Continuous (fun y : Ultrapower (RealFiltration L) => y.truncate R) :=
    (LipschitzWith.mk_one (fun _ _ => Ultralimit.dist_truncate_le _ _ R)).continuous
  refine tendsto_nhds_unique_of_eventuallyEq ((cont.tendsto _).comp (tendsto_boundedPart x))
    tendsto_const_nhds ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually (eventually_ge_atTop R)]
    with n high
  exact successive x high

theorem boundedPart_fixed : boundedPart (boundedPart x) = boundedPart x := by
  apply tendsto_nhds_unique (tendsto_boundedPart _)
  simpa only [truncate_boundedPart] using tendsto_boundedPart x

theorem boundedPart_eq_iff :
    boundedPart x = x ↔ Tendsto (fun n : ℕ => x.truncate n) atTop (𝓝 x) :=
  ⟨fun h => (tendsto_boundedPart x).trans_eq (congrArg _ h),
    tendsto_nhds_unique (tendsto_boundedPart x)⟩

end JetGeometry
