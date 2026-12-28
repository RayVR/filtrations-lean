import FlatEvents

/-!
# Read a filtration as a real random variable

Take the supremum of rational levels at which the Boolean
coordinate holds. For each real level its upper event agrees
almost surely with the specified lattice event. The tail
bound rules out infinite values.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

universe u
namespace HeightGeometry.FlatLaw

variable {L : Type u} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {E : L → Set Ω}
  {V J A B : L}
variable {P : Measure Ω} [IsProbabilityMeasure P] {x y : RealFiltration L}
  {a b : ℝ}

open Classical in
/-- A measurable cut, initially with values in the extended reals. -/
def cut (E : L → Set Ω) (x : RealFiltration L) (ω : Ω) : EReal :=
  ⨆ q : ℚ, if ω ∈ E (x.step q) then ((q:ℝ) : EReal) else ⊥

/-- The real value of a filtration in one flat. -/
def read (E : L → Set Ω) (x : RealFiltration L) (ω : Ω) : ℝ := (cut E x ω).toReal

theorem real_le {S T : Set Ω} (h : S ≤ᵐ[P] T) : P.real S ≤ P.real T :=
  ENNReal.toReal_mono (measure_ne_top P T) (measure_mono_ae h)

namespace Law

omit [IsProbabilityMeasure P] in
theorem measurable_cut (h : Law D P E) (x : RealFiltration L) :
    Measurable (cut E x) := by
  classical
  exact .iSup fun _ => Measurable.ite (h.1 _) measurable_const measurable_const

omit [IsProbabilityMeasure P] in
theorem measurable (h : Law D P E) (x : RealFiltration L) :
    Measurable (read E x) := (h.measurable_cut x).ereal_toReal

theorem below (h : Law D P E) (hx : x.StepsIn D) (a : ℝ) :
    E (x.step a) ≤ᵐ[P] {ω | (a:EReal) ≤ cut E x ω} := by
  classical
  have good : ∀ᵐ ω ∂P, ∀ q : ℚ, (q:ℝ) < a → ω ∈ E (x.step a) → ω ∈ E (x.step q) := by
    rw [ae_all_iff]
    intro q
    by_cases lt : (q:ℝ) < a
    · exact (h.mono (hx a) (hx q) (x.antitone_step lt.le)).mono fun _ m _ => m
    exact .of_forall fun _ t => (lt t).elim
  filter_upwards [good] with ω ok
  intro yes
  by_contra! no
  obtain ⟨b,lb,ub⟩ := EReal.exists_between_coe_real no
  obtain ⟨q,lq,uq⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp ub)
  have le : ((q:ℝ):EReal) ≤ cut E x ω := by
    unfold cut
    exact le_iSup_of_le q (by rw [ite_eq_left (ok q uq yes)])
  exact (lb.trans (EReal.coe_lt_coe_iff.mpr lq)).not_ge le

theorem above (h : Law D P E) (hx : x.StepsIn D) (lt : b < a) :
    {ω | (a:EReal) ≤ cut E x ω} ≤ᵐ[P] E (x.step b) := by
  classical
  have good : ∀ᵐ ω ∂P, ∀ q : ℚ, b < (q:ℝ) → ω ∈ E (x.step q) → ω ∈ E (x.step b) := by
    rw [ae_all_iff]
    intro q
    by_cases lq : b < (q:ℝ)
    · exact (h.mono (hx q) (hx b) (x.antitone_step lq.le)).mono fun _ m _ => m
    exact .of_forall fun _ t => (lq t).elim
  filter_upwards [good] with ω ok
  intro yes
  have lc : (b:EReal) < cut E x ω := (EReal.coe_lt_coe_iff.mpr lt).trans_le yes
  obtain ⟨q,hq⟩ := lt_iSup_iff.mp lc
  split at hq
  · rename_i eq
    exact ok q (EReal.coe_lt_coe_iff.mp hq) eq
  exact (not_lt_of_ge bot_le hq).elim

theorem cut_step (h : Law D P E) (hx : x.StepsIn D) (a : ℝ) :
    E (x.step a) =ᵐ[P] {ω | (a:EReal) ≤ cut E x ω} := by
  have low := h.below hx a
  refine event_eq low (le_antisymm (real_le low) ?_) (h.1 _)
  rw [h.mass (hx a)]
  apply ge_of_tendsto ((continuous_val.tendsto _).comp (x.continuousWithinAt_step a).tendsto)
  filter_upwards [eventually_mem_nhdsWithin] with b hb
  exact (real_le (h.above hx (show b < a from hb))).trans_eq (h.mass (hx b))

end Law
end HeightGeometry.FlatLaw
