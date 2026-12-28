import ExcessIntersection
import FibreTail

/-!
# Splitting the degree at a pair of cutoffs

The integral over the two outer ranges is the degree of the flag
that moves each jump toward zero by the cutoff, stopping at zero.
Both endpoint steps have degree zero.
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

theorem shift_steps (h : x.HasFiniteDegreeSteps) (c : ℝ) :
    HasFiniteDegreeSteps (x.shift c) := ⟨h.isFinite.shift _,h.stepsIn.shift _⟩

theorem inf_steps (hx : x.HasFiniteDegreeSteps) (hy : y.HasFiniteDegreeSteps) :
    HasFiniteDegreeSteps (x ⊓ y) := by
  refine ⟨?_,fun a => (finiteDegree M).infClosed (hx.stepsIn a) (hy.stepsIn a)⟩
  exact (Set.Finite.image2 (· ⊓ ·) hx.isFinite hy.isFinite).subset
    (Set.range_subset_iff.mpr fun a =>
      ⟨_,Set.mem_range_self a,_,Set.mem_range_self a,rfl⟩)

theorem sup_steps (hx : x.HasFiniteDegreeSteps) (hy : y.HasFiniteDegreeSteps) :
    HasFiniteDegreeSteps (x ⊔ y) := by
  refine ⟨?_,fun a => (finiteDegree M).supClosed (hx.stepsIn a) (hy.stepsIn a)⟩
  exact (Set.Finite.image2 (· ⊔ ·) hx.isFinite hy.isFinite).subset
    (Set.range_subset_iff.mpr fun a =>
      ⟨_,Set.mem_range_self a,_,Set.mem_range_self a,rfl⟩)

theorem flat_steps (c : ℝ) : HasFiniteDegreeSteps (C c : BundleFiltration M) := by
  have hz : HasFiniteDegreeSteps (0 : BundleFiltration M) :=
    ⟨(stepsIn_zero (𝒟 := {⊤,⊥}) (by simp) (by simp)).isFinite (by simp),
      stepsIn_zero top_mem_finiteDegree bot_mem⟩
  exact shift_steps hz c

theorem degree_integral (h : x.HasFiniteDegreeSteps) :
    Integrable (fun a => d (x.step a)) := by
  simpa [step_zero,apply_ite Subbundle.quotientDegree] using h.isFinite.integrable_sub d

theorem degree_formula (x : BundleFiltration M) : Q x = ∫ a, d (x.step a) := by
  simp [BundleFiltration.quotientDegree,lovasz,step_zero,apply_ite Subbundle.quotientDegree]

theorem degree_slide (h : x.HasFiniteDegreeSteps) (c : ℝ) : Q (x.shift c) = Q x := by
  simp only [BundleFiltration.quotientDegree,lovasz_shift d (h.isFinite.integrable_sub d),
    quotientDegree_top,quotientDegree_bot,sub_self,mul_zero,add_zero]

theorem layer_split (h : x.HasFiniteDegreeSteps) (R : ℝ≥0) :
    Q (x.truncate R) + (Q (x ⊓ C (-R)) + Q (x ⊔ C R)) = Q x := by
  simp only [degree_formula]
  rw [← integral_add' (degree_integral (inf_steps h (flat_steps _)))
    (degree_integral (sup_steps h (flat_steps _))),
    ← integral_add (degree_integral (cut_steps h R))
      ((degree_integral (inf_steps h (flat_steps _))).add
        (degree_integral (sup_steps h (flat_steps _))))]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [Pi.add_apply,step_truncate,step_inf,step_sup,step_const]
  have pos := R.coe_nonneg
  split_ifs <;> first | linarith | simp

theorem outside_steps (h : x.HasFiniteDegreeSteps) (R : ℝ≥0) :
    HasFiniteDegreeSteps (0 ⊓ x.shift R ⊔ x.shift (-R)) :=
  sup_steps (inf_steps (by simpa only [const_zero] using flat_steps (M := M) 0)
    (shift_steps h _)) (shift_steps h _)

/-- Each jump contributes on one interval of the truncated flag
and at most one of the two outer intervals. -/
theorem degree_layers (h : x.HasFiniteDegreeSteps) (R : ℝ≥0) :
    Q (x.truncate R) + Q (0 ⊓ x.shift R ⊔ x.shift (-R)) = Q x := by
  refine Eq.trans ?_ (layer_split h R)
  apply congrArg (_ + ·)
  rw [← degree_slide (inf_steps h (flat_steps (-R))) R,
    ← degree_slide (sup_steps h (flat_steps R)) (-R)]
  simp only [degree_formula]
  rw [← integral_add (degree_integral (shift_steps (inf_steps h (flat_steps _)) _))
    (degree_integral (shift_steps (sup_steps h (flat_steps _)) _))]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have le : x.step (a + R) ≤ x.step (a - R) :=
    x.antitone_step (by linarith only [R.coe_nonneg])
  simp only [step_inf,step_sup,step_shift,step_const,step_zero]
  split_ifs <;> first | linarith | simp [sup_eq_left.mpr le]

end JetGeometry
