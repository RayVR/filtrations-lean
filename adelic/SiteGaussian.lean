import PairVolume
import Mathlib

/-!
# A single product law for all the labels of a frame

Site (q,i) contributes an independent centered normal
variable of variance log q. When q is one, that variable
is identically zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Discrete Real
open scoped NNReal ENNReal

namespace HeightGeometry.SiteLaw
local notation "Samples" => (Site → ℝ)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "Q(" ξ ")" => (NNReal.mk (siteVariance (ξ)) siteVariance_nonneg)

/-- The variance of one site. -/
def weight (i : Site) : ℝ≥0 := ⟨log (i.1:ℕ),log_nonneg (Nat.one_le_cast.mpr i.1.pos)⟩

/-- The joint law before the evaluation of any columns. -/
def law : Measure Samples := Measure.infinitePi (fun i => gaussianReal 0 (weight i))

instance : IsProbabilityMeasure law := by unfold law; infer_instance

variable (ξ : Site →₀ ℝ)

theorem finite_sum (s : Finset Site) :
    law.map (fun ω => ∑ i ∈ s, ξ i * ω i) =
      gaussianReal 0 (∑ i ∈ s, NNReal.mk (ξ i^2) (sq_nonneg _)*weight i) := by
  let f (i : Site) (ω : Samples) := ξ i * ω i
  have mf (i : Site) : Measurable (f i) := measurable_const.mul (measurable_pi_apply i)
  have joint : iIndepFun f law :=
    iIndepFun_infinitePi (X := fun i t => ξ i*t) fun i => measurable_const.mul measurable_id
  have one (i : Site) : law.map (f i) =
      gaussianReal 0 (NNReal.mk (ξ i^2) (sq_nonneg _)*weight i) := by
    change law.map ((fun t => ξ i*t) ∘ (fun ω => ω i)) = _
    rw [← Measure.map_map (show Measurable (fun t : ℝ => ξ i*t) from measurable_const.mul measurable_id) (measurable_pi_apply i),
      law,Measure.infinitePi_map_eval,gaussianReal_map_const_mul,mul_zero]
  have eq (t : Finset Site) : (fun ω => ∑ i ∈ t, ξ i * ω i) = ∑ i ∈ t, f i :=
    funext fun ω => (Finset.sum_apply ω t f).symm
  rw [eq]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,gaussianReal_zero_var]
    exact (Measure.map_const _ 0).trans (by rw [measure_univ,one_smul])
  | @insert i s hi ih =>
    have ind := (joint.indepFun_finsetSum_of_notMem mf hi).symm
    have ms : Measurable (∑ j ∈ s, f j) := by
      rw [← eq]
      exact s.measurable_sum (fun j _ => mf j)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ind.map_add_eq_map_conv_map (mf i) ms,
      one,ih,gaussianReal_conv_gaussianReal,zero_add]

theorem projection :
    law.map (fun ω => Finsupp.linearCombination ℝ ω ξ) = gaussianReal 0 Q(ξ) := by
  have eq : (∑ i ∈ ξ.support, NNReal.mk (ξ i^2) (sq_nonneg _)*weight i) = Q(ξ) := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    rfl
  exact (finite_sum ξ ξ.support).trans (by rw [eq])

/-- Each outcome gives one linear score for all columns. -/
def score (ω : Samples) : V →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ ω).coprod (LinearMap.id : ℝ →ₗ[ℝ] ℝ)

theorem score_eq (ω : Samples) (u : ℝ) :
    score ω (ξ,u) = (∑ i ∈ ξ.support, ξ i * ω i)+u := rfl

theorem measurable_score (x : V) : Measurable (fun ω => score ω x) := by
  obtain ⟨v,u⟩ := x
  simp_rw [score_eq]
  exact (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_pi_apply i)).add measurable_const

theorem unit_score (ω : Samples) : score ω (0,1) = 1 := by simp [score_eq]

theorem integrable_score (x : V) : Integrable (fun ω => score ω x) law := by
  obtain ⟨v,u⟩ := x
  have m : Measurable (fun ω : Samples => Finsupp.linearCombination ℝ ω v) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have h : Integrable id (law.map (fun ω => Finsupp.linearCombination ℝ ω v)) := by
    rw [projection]
    exact (memLp_id_gaussianReal 1).integrable (by simp)
  exact (h.comp_measurable m).add (integrable_const u)

end HeightGeometry.SiteLaw
