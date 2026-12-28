import ExcessIntersection

/-!
# The total loss of squared fibre distance

Integrate the excess intersection estimate twice. The cost of
one filtration is multiplied by the width of the interval of
jumps of the other one. The bound does not involve the number
of points or the number of steps.
-/

noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

private theorem lovasz_error {L : Type*} [CompleteMetricLattice L] {x : RealFiltration L}
    (hx : x.IsFinite) {R : ℝ≥0} (cap : x.IsBounded R) (p q : L → ℝ) (c : ℝ)
    (bot : p ⊥ = q ⊥) (top : p ⊤ = q ⊤) (le : ∀ a, p (x.step a) ≤ q (x.step a) + c) :
    lovasz p x ≤ lovasz q x + 2 * R * c := by
  have integrable : Integrable ((Set.Ioc (-(R:ℝ)) R).indicator fun _ => c) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have eq (a : ℝ) : p (step 0 a) = q (step 0 a) := by
    rw [step_zero]
    split <;> assumption
  have pointwise (a : ℝ) : p (x.step a) - p (step 0 a) ≤
      q (x.step a) - q (step 0 a) + (Set.Ioc (-(R:ℝ)) R).indicator (fun _ => c) a := by
    rw [eq]
    by_cases h : a ∈ Set.Ioc (-(R:ℝ)) R
    · rw [Set.indicator_of_mem h]
      linarith only [le a]
    rw [Set.indicator_of_notMem h,add_zero]
    by_cases low : a ≤ -(R:ℝ)
    · rw [cap.top _ low,top]
    rw [cap.bot _ (lt_of_not_ge fun high => h ⟨not_le.mp low,high⟩),bot]
  have bound := integral_mono (hx.integrable_sub p) ((hx.integrable_sub q).add integrable) pointwise
  simp only [Pi.add_apply] at bound
  rw [integral_add (hx.integrable_sub q) integrable,integral_indicator_const c measurableSet_Ioc,
    Real.volume_real_Ioc,max_eq_left (by linarith [R.coe_nonneg] : 0 ≤ (R:ℝ) - -R),smul_eq_mul,
    sub_neg_eq_add,← two_mul] at bound
  exact bound

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {x y : BundleFiltration M} {R T : ℝ≥0}

private theorem fibre_bot (s : OnePoint K) : fibre s (⊥ : Subbundle M) = ⊥ :=
  (fibre s).map_bot'

private theorem fibre_top (s : OnePoint K) : fibre s (⊤ : Subbundle M) = ⊤ :=
  (fibre s).map_top'

private theorem fibre_indicator_sum {a : Subbundle M} (ha : a ∈ finiteDegree M)
    (hy : y.HasFiniteDegreeSteps) (bound : y.IsBounded T) (S : Finset (OnePoint K)) :
    ∑ s ∈ S, ⟪indicator (fibre s a),y.map (fibre s)⟫ ≤
      S.card * ⟪indicator a,y⟫ + y.quotientDegree + 2 * T * a.quotientDegree := by
  let p := fun b : Subbundle M => ∑ s ∈ S, val (fibre s a ⊓ fibre s b)
  let q := (fun b : Subbundle M => (S.card:ℝ) * val (a ⊓ b)) + Subbundle.quotientDegree
  have basic := lovasz_error hy.isFinite bound p q a.quotientDegree
    (by simp only [p,q,Pi.add_apply,fibre_bot,inf_bot_eq,CompleteMetricLattice.val_bot,
      Subbundle.quotientDegree_bot,Finset.sum_const,nsmul_eq_mul,add_zero])
    (by simp only [p,q,Pi.add_apply,fibre_top,inf_top_eq,MetricLatticeHom.val_map,
      Subbundle.quotientDegree_top,Finset.sum_const,nsmul_eq_mul,add_zero]) (fun t => by
      have le := excess_intersection ha (hy.stepsIn t) S
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at le
      have pos (b : Subbundle M) : 0 ≤ b.quotientDegree :=
        Real.iSup_nonneg fun _ => sectionDeficit_nonneg _
      simp only [p,q,Pi.add_apply]
      linarith only [le,pos (a ⊓ y.step t),pos (a ⊔ y.step t)])
  simp only [inner_indicator_eq_lovasz_val_inf,lovasz_map,BundleFiltration.quotientDegree]
  simpa only [p,q,hy.isFinite.lovasz_sum,hy.isFinite.lovasz_add,lovasz_const_mul] using basic

/-- Excess inner product is bounded by the sum of the two
cross terms between a degree and a range of jumps. -/
theorem fibre_inner_sum (hx : x.HasFiniteDegreeSteps) (hy : y.HasFiniteDegreeSteps)
    (left : x.IsBounded R) (right : y.IsBounded T) (S : Finset (OnePoint K)) :
    ∑ s ∈ S, ⟪x.map (fibre s),y.map (fibre s)⟫ ≤
      S.card * ⟪x,y⟫ + 2 * T * x.quotientDegree + 2 * R * y.quotientDegree := by
  let p := fun a : Subbundle M => ∑ s ∈ S, ⟪indicator (fibre s a),y.map (fibre s)⟫
  let q := (fun a : Subbundle M => (S.card:ℝ) * ⟪indicator a,y⟫) +
    (fun a : Subbundle M => 2 * T * a.quotientDegree)
  have basic := lovasz_error hx.isFinite left p q y.quotientDegree
    (by simp only [p,q,Pi.add_apply,fibre_bot,inner_indicator_eq_lovasz_val_inf,lovasz_map,
      bot_inf_eq,CompleteMetricLattice.val_bot,Subbundle.quotientDegree_bot,mul_zero,add_zero,
      Finset.sum_const,nsmul_eq_mul])
    (by simp only [p,q,Pi.add_apply,fibre_top,inner_indicator_eq_lovasz_val_inf,lovasz_map,
      top_inf_eq,MetricLatticeHom.val_map,Subbundle.quotientDegree_top,mul_zero,add_zero,
      Finset.sum_const,nsmul_eq_mul]) (fun t => by
      simp only [p,q,Pi.add_apply]
      rw [add_right_comm]
      exact fibre_indicator_sum (hx.stepsIn t) hy right S)
  simp only [inner_eq_lovasz x,inner_eq_lovasz (x.map _),lovasz_map,BundleFiltration.quotientDegree]
  simpa only [p,q,hx.isFinite.lovasz_sum,hx.isFinite.lovasz_add,lovasz_const_mul,BundleFiltration.quotientDegree] using basic

/-- No finite number of exceptional points can cause a larger
total loss. Each summand is nonnegative. -/
theorem fibre_square_loss (hx : x.HasFiniteDegreeSteps) (hy : y.HasFiniteDegreeSteps)
    (left : x.IsBounded R) (right : y.IsBounded T) (S : Finset (OnePoint K)) :
    ∑ s ∈ S, (dist x y ^ 2 - dist (x.map (fibre s)) (y.map (fibre s)) ^ 2) ≤
      4 * (T * x.quotientDegree + R * y.quotientDegree) := by
  simp only [CatZeroCone.dist_sq_eq,RealFiltration.norm_map,sub_sub_sub_cancel_left,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  linear_combination 2 * fibre_inner_sum hx hy left right S

end JetGeometry
