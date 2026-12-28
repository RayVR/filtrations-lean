import LineIntegrals
import EdgeOverlap

/-!
# The overlap along a line of shifts

The overlap is continuous. It decays exponentially when
the shifts move in opposite directions. With one shift
fixed it tends to the full value of the fixed entry at
one end and to zero at the other.
-/

noncomputable section
open Matrix Discrete Discrete.PartitionProfile Real Set Filter Topology
open scoped NNReal

namespace HeightGeometry.Edge

variable {O : Type} [CommRing O] (N : Gaussian.GaussianRank O)
open Gaussian

variable (g : LocalPerm)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "J" => (Unit ⊕ Unit)

open MeasureTheory Lines
variable (ξ η : Site →₀ ℝ) {a b : ℝ}


theorem overlap_continuous {T : Type*} [TopologicalSpace T] {u v : T → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => overlap N g (ξ,u x) (η,v x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have cl : Continuous (fun y => ‖laplace (ξ,u y)-laplace (ξ,u x)‖ +
      ‖laplace (η,v y)-laplace (η,v x)‖) := by unfold laplace; fun_prop
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_)
    (by simpa only [sub_self,norm_zero,zero_add] using cl.tendsto x)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (overlap N g (ξ,u x) (η,v y)) _).trans ?_
  rw [overlap_swap N g (ξ,u y),overlap_swap N g (ξ,u x) (η,v y)]
  simp only [Real.norm_eq_abs]
  refine add_le_add (overlap_change N g _ _ _ _) ?_
  rw [overlap_swap N g (η,v y)]
  exact overlap_change N g _ _ _ _

/-- A line with fixed weighted mean shift. -/
def sectionValue (a b s r : ℝ) : ℝ :=
  overlap N g (ξ,s-b*r) (η,s+a*r)

theorem section_bound (a b s r : ℝ) :
    0 ≤ sectionValue N g ξ η a b s r ∧
    sectionValue N g ξ η a b s r ≤
      peak a b (s+siteVariance ξ/2) (s+siteVariance η/2) r := by
  unfold sectionValue
  obtain ⟨nn,up⟩ := overlap_bounds N g (ξ,s-b*r) (η,s+a*r)
  have low := overlap_le N g (ξ,s-b*r) (η,s+a*r)
  unfold laplace at low up
  unfold peak
  rw [show s+siteVariance ξ/2-b*r = s-b*r+siteVariance ξ/2 by ring,
    show s+siteVariance η/2+a*r = s+a*r+siteVariance η/2 by ring]
  exact ⟨nn,le_min low up⟩

theorem section_int (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    Integrable (sectionValue N g ξ η a b s) := by
  refine (peak_int ha hb (s+siteVariance ξ/2) (s+siteVariance η/2)).mono'
    (overlap_continuous N g ξ η (u := fun r => s-b*r) (v := fun r => s+a*r)
      (by fun_prop) (by fun_prop)).aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (section_bound N g ξ η a b s r).1]
  exact (section_bound N g ξ η a b s r).2

theorem fixed_int (x : V) (ha : 0 < a) (s : ℝ) :
    Integrable (fun r => overlap N g x (η,s+a*r) -
      (Ioi (0:ℝ)).indicator (fun _ => laplace x) r) := by
  have cont : Continuous (fun r => overlap N g x (η,s+a*r)) :=
    overlap_continuous N g x.1 η (u := fun _ => x.2) continuous_const (by fun_prop)
  have meas : AEStronglyMeasurable (fun r => overlap N g x (η,s+a*r) -
      (Ioi (0:ℝ)).indicator (fun _ => laplace x) r) volume :=
    cont.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator measurableSet_Ioi)
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · refine ((integrableOn_exp_mul_Iic ha 0).integrable.const_mul
      (exp (s+siteVariance η/2))).mono' meas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Iic (a := (0:ℝ)))] with r hr
    have h := overlap_bounds N g x (η,s+a*r)
    rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from fun h => (not_lt.mpr (show r ≤ 0 from hr)) h),sub_zero,
      Real.norm_eq_abs,abs_of_nonneg h.1,← exp_add,
      show s+siteVariance η/2+a*r = s+a*r+siteVariance η/2 by ring]
    exact h.2
  let c := x.2+(x.2-s)+siteVariance (x.1+(x.1-η))/2
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).integrable.const_mul (exp c)).mono'
    meas.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  rw [indicator_of_mem hr,Real.norm_eq_abs,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (overlap_le N g _ _)),← exp_add]
  refine (deficit N g _ _).trans ?_
  unfold laplace c
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  exact le_of_eq (congrArg exp (by ring))

end HeightGeometry.Edge
