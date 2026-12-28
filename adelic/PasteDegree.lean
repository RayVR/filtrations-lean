import DegreeLayers

/-!
# Insert bounded jumps between the outer jumps of another flag

Clamp the first flag to the interval between two translates of
the second flag. In the middle range submodularity bounds the
degree of the meet and join. Beyond that range only the outer
flag contributes. The two translated ranges are disjoint.
-/

noncomputable section
open ParabolicBundle RankModule BundleFiltration RealFiltration Subbundle
  Filter Topology MeasureTheory
open scoped NNReal

namespace JetGeometry
variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {x y : BundleFiltration M}
local notation "d" => Subbundle.quotientDegree
local notation "Q" => BundleFiltration.quotientDegree
local notation "C" => RealFiltration.const

private theorem pair_bound {u v : Subbundle M}
    (hu : u ∈ finiteDegree M) (hv : v ∈ finiteDegree M) :
    d (u ⊓ v) ≤ d u + d v ∧ d (u ⊔ v) ≤ d u + d v := by
  have h := excess_intersection hu hv ∅
  rw [Finset.sum_empty] at h
  have nn (w : Subbundle M) : 0 ≤ d w := Real.iSup_nonneg fun _ => sectionDeficit_nonneg _
  constructor <;> linarith only [h,nn (u ⊓ v),nn (u ⊔ v)]

private theorem middle_degree (hx : x.HasFiniteDegreeSteps) (hy : y.HasFiniteDegreeSteps)
    (R : ℝ≥0) (a : ℝ) :
    d (((x.truncate R ⊓ y.shift R) ⊔ y.shift (-R)).step a) ≤
      d ((x.truncate R).step a) +
        (d (((y ⊓ C 0).shift R).step a) + d (((y ⊔ C 0).shift (-R)).step a)) := by
  simp only [step_inf,step_sup,step_shift,step_const]
  by_cases low : a ≤ -R
  · have le : y.step (a - -R) ≤ y.step (a - R) := y.antitone_step (by linarith [R.coe_nonneg])
    rw [step_truncate,ite_eq_left low,ite_eq_left (by linarith [R.coe_nonneg] : a - R ≤ 0),
      ite_eq_left (by linarith : a - -R ≤ 0),top_inf_eq,sup_eq_left.mpr le,inf_top_eq,
      sup_top_eq,quotientDegree_top,add_zero,zero_add]
  by_cases high : a ≤ R
  · rw [ite_eq_left (by linarith : a - R ≤ 0),ite_eq_right (by linarith : ¬ a - -R ≤ 0),
      inf_top_eq,sup_bot_eq]
    have h := (cut_steps hx R).stepsIn a
    have left := hy.stepsIn (a - R)
    have right := hy.stepsIn (a - -R)
    exact (pair_bound ((finiteDegree M).infClosed h left) right).2.trans
      ((add_le_add_left (pair_bound h left).1 _).trans_eq (add_assoc ..))
  rw [step_truncate,ite_eq_right low,ite_eq_right high,ite_eq_right (by linarith : ¬ a - R ≤ 0),
    ite_eq_right (by linarith : ¬ a - -R ≤ 0),bot_inf_eq,bot_sup_eq,inf_bot_eq,
    sup_bot_eq,quotientDegree_bot,zero_add,zero_add]

theorem paste_steps (hx : x.HasFiniteDegreeSteps) (hy : y.HasFiniteDegreeSteps) (R : ℝ≥0) :
    HasFiniteDegreeSteps (x.truncate R ⊓ y.shift R ⊔ y.shift (-R)) :=
  sup_steps (inf_steps (cut_steps hx _) (shift_steps hy _)) (shift_steps hy _)

theorem paste_degree (hx : x.HasFiniteDegreeSteps) (hy : y.HasFiniteDegreeSteps) (R : ℝ≥0) :
    Q (x.truncate R ⊓ y.shift R ⊔ y.shift (-R)) ≤ Q x + Q y := by
  have lo := inf_steps hy (flat_steps 0)
  have hi := sup_steps hy (flat_steps 0)
  have sum : Q ((y ⊓ C 0).shift R) + Q ((y ⊔ C 0).shift (-R)) ≤ Q y := by
    rw [degree_slide lo,degree_slide hi]
    rw [← layer_split hy 0,NNReal.coe_zero,neg_zero]
    exact le_add_of_nonneg_left (quotientDegree_nonneg _)
  refine le_trans ?_ (add_le_add (cut_degree hx R) sum)
  simp only [degree_formula]
  have a := degree_integral (shift_steps lo R)
  have b := degree_integral (shift_steps hi (-R))
  have c := degree_integral (cut_steps hx R)
  rw [← integral_add' a b,← integral_add c (a.add b)]
  exact integral_mono (degree_integral (paste_steps hx hy R)) (c.add (a.add b))
    (middle_degree hx hy R)

end JetGeometry
