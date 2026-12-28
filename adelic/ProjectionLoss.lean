import New.Foundations.RankModule.Filtration

/-!
# Loss of dimension under a projection between filtered spaces

An integral map can lose dimension after reduction.
A uniform bound on that loss controls both directions
of the comparison when the total weights agree.
-/

noncomputable section
open CatZeroCone MetricLattice RealFiltration MeasureTheory
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {L N : Type*} [CompleteMetricLattice L] [CompleteMetricLattice N]
  {x : RealFiltration L} {y : RealFiltration N} {R K : ℝ}

/-- Integrate the pointwise gap only where a step can change. -/
theorem bounded_lovasz_gap (r : 0 ≤ R) (bx : x.IsBounded R) (by' : y.IsBounded R)
    {u : L → ℝ} {v : N → ℝ}
    (intx : Integrable fun a => u (x.step a) - u (step 0 a))
    (inty : Integrable fun a => v (y.step a) - v (step 0 a))
    (top : u ⊤ = v ⊤) (bot : u ⊥ = v ⊥)
    (bound : ∀ a, u (x.step a) - v (y.step a) ≤ K) :
    lovasz u x - lovasz v y ≤ 2 * R * K := by
  let I := Set.Ioc (-R) R
  have box : Integrable (I.indicator (fun _ => K)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have value : (∫ a, I.indicator (fun _ => K) a) = 2 * R * K := by
    rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le (by linarith),
      smul_eq_mul]
    ring
  rw [lovasz,lovasz,← integral_sub intx inty,← value]
  apply integral_mono (intx.sub inty) box
  intro a
  have same : u (step 0 a) = v (step 0 a) := by
    rw [step_zero,step_zero]
    split <;> assumption
  simp only [Pi.sub_apply]
  rw [same,sub_sub_sub_cancel_right]
  by_cases h : a ∈ I
  · rw [Set.indicator_of_mem h]
    exact bound a
  rw [Set.indicator_of_notMem h]
  rcases le_or_gt a (-R) with l | l
  · rw [bx.top _ l,by'.top _ l,top,sub_self]
  have high : R < a := lt_of_not_ge fun e => h ⟨l,e⟩
  rw [bx.bot _ high,by'.bot _ high,bot,sub_self]

private theorem restricted_excess (x : RealFiltration L) (S : L) :
    lovasz (fun U => val (S ⊓ U) - val U) x = ⟪indicator S,x⟫ - x.mean := by
  have base : Integrable fun a => val (x.step a) - val (step (0 : RealFiltration L) a) := by
    simpa using x.integrable_val_inf_sub ⊤
  rw [inner_indicator_eq_lovasz_val_inf,mean,lovasz,lovasz,lovasz,
    ← integral_sub (x.integrable_val_inf_sub S) base]
  congr 1
  ext a
  ring

private theorem integrable_excess (x : RealFiltration L) (S : L) :
    Integrable fun a => (val (S ⊓ x.step a) - val (x.step a)) -
      (val (S ⊓ step 0 a) - val (step (0 : RealFiltration L) a)) := by
  have base : Integrable fun a => val (x.step a) - val (step (0 : RealFiltration L) a) := by
    simpa using x.integrable_val_inf_sub ⊤
  have eq : (fun a => (val (S ⊓ x.step a) - val (x.step a)) -
      (val (S ⊓ step 0 a) - val (step (0 : RealFiltration L) a))) =
      ((fun a => val (S ⊓ x.step a) - val (S ⊓ step 0 a)) -
        fun a => val (x.step a) - val (step (0 : RealFiltration L) a)) := by
    funext a
    exact sub_sub_sub_comm ..
  rw [eq]
  exact (x.integrable_val_inf_sub S).sub base

theorem projection_loss (r : 0 ≤ R) (bx : x.IsBounded R) (by' : y.IsBounded R)
    (tops : val (⊤ : L) = val (⊤ : N)) (meanEq : x.mean = y.mean)
    (f : L → N) (mono : Monotone f) (loss : ∀ S, val S - val (f S) ≤ K)
    (steps : ∀ a, f (x.step a) ≤ y.step a)
    {S : L} {T : N} (ranks : val S = val T) (maps : f S ≤ T)
    (join : ∀ U V, f (U ⊔ V) = f U ⊔ f V) :
    |⟪indicator S,x⟫ - ⟪indicator T,y⟫| ≤ 2 * R * K := by
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · rw [inner_indicator_eq_lovasz_val_inf,inner_indicator_eq_lovasz_val_inf]
    refine bounded_lovasz_gap r bx by' (u := fun U => val (S ⊓ U))
      (v := fun V => val (T ⊓ V)) (x.integrable_val_inf_sub S)
      (y.integrable_val_inf_sub T) (by simpa only [inf_top_eq] using ranks) (by simp [CompleteMetricLattice.val_bot]) ?_
    intro a
    have incl : f (S ⊓ x.step a) ≤ T ⊓ y.step a :=
      le_inf ((mono inf_le_left).trans maps) ((mono inf_le_right).trans (steps a))
    exact (sub_le_sub_left (val_mono incl) _).trans (loss _)
  have le := bounded_lovasz_gap (K := K) r by' bx
    (u := fun V => val (T ⊓ V) - val V) (v := fun U => val (S ⊓ U) - val U)
    (integrable_excess y T) (integrable_excess x S) (by simp [ranks,tops]) (by simp)
    (fun a => by
      have incl : f (S ⊔ x.step a) ≤ T ⊔ y.step a := by
        rw [join]
        exact sup_le_sup maps (steps a)
      linarith only [loss (S ⊔ x.step a),val_mono incl,ranks,
        val_sup_add_val_inf S (x.step a),val_sup_add_val_inf T (y.step a)])
  rwa [restricted_excess,restricted_excess,meanEq,sub_sub_sub_cancel_right] at le

end JetGeometry
