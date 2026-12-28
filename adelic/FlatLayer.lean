import FlatAddition

/-!
# Integrals of signed levels

A level contributes one between zero and a positive value.
It contributes minus one between a negative value and zero.
The integral recovers the value. The integral of the absolute
value is the length of that interval.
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

/-- The signed contribution at level a of a variable with value r. -/
def layer (r a : ℝ) : ℝ := (if a ≤ r then 1 else 0) - if a ≤ 0 then 1 else 0

theorem layer_pos (r : ℝ) (pos : 0 ≤ r) : layer r = (Ioc 0 r).indicator 1 := by
  ext a
  simp only [layer,Set.indicator,mem_Ioc,Pi.one_apply]
  split_ifs <;> norm_num
  all_goals grind

theorem layer_neg (r : ℝ) (neg : r ≤ 0) : layer r = -((Ioc r 0).indicator 1) := by
  ext a
  simp only [layer,Set.indicator,mem_Ioc,Pi.one_apply,Pi.neg_apply]
  split_ifs <;> norm_num
  all_goals grind

theorem layer_int (r : ℝ) : (∫ a, layer r a) = r := by
  rcases le_total 0 r with ge|le
  · rw [layer_pos r ge,integral_indicator_one measurableSet_Ioc,Real.volume_real_Ioc]
    simp [ge]
  simp only [layer_neg r le,Pi.neg_apply,integral_neg,integral_indicator_one measurableSet_Ioc,Real.volume_real_Ioc]
  simp [le]

theorem layer_measurable {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun z : ℝ × Ω => layer (f z.2) z.1) := by
  unfold layer
  exact (Measurable.ite (measurableSet_le measurable_fst (hf.comp measurable_snd))
    measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_le measurable_fst measurable_const)
        measurable_const measurable_const)

namespace Law

theorem layer_as_event (h : Law D P E) (hx : x.StepsIn D)
    (one : val (⊤ : L) = 1) (top : ⊤ ∈ D) (bot : ⊥ ∈ D) (a : ℝ) :
    (fun ω => layer (read E x ω) a) =ᵐ[P]
      fun ω => (E (x.step a)).indicator 1 ω - (E (RealFiltration.step 0 a)).indicator 1 ω := by
  have z : E (RealFiltration.step 0 a) =ᵐ[P] Set.ofPred (fun _ => a ≤ 0) := by
    rw [step_zero]
    split_ifs with le
    · simp only [le, ofPred_true]
      exact event_eq (.of_forall fun _ _ => trivial) (by rw [h.mass top,one,probReal_univ]) (h.1 _)
    simp only [le, ofPred_false]
    symm
    exact event_eq (.of_forall fun _ p => p.elim) (by rw [h.mass bot,val_bot,measureReal_empty])
      MeasurableSet.empty
  filter_upwards [z,h.level hx one a] with ω hz hw
  simp only [layer,Set.indicator,Pi.one_apply,hw,hz]

theorem layer_integrable (h : Law D P E) (hx : x.StepsIn D)
    (one : val (⊤ : L) = 1) (top : ⊤ ∈ D) (bot : ⊥ ∈ D) (a : ℝ) :
    Integrable (fun ω => layer (read E x ω) a) P := by
  have ind (A) : Integrable ((E A).indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator (h.1 _)
  exact ((ind _).sub (ind _)).congr (h.layer_as_event hx one top bot a).symm

theorem layer_norm (h : Law D P E) (hx : x.StepsIn D) (one : val (⊤ : L) = 1) (a : ℝ) :
    (∫ ω, ‖layer (read E x ω) a‖ ∂P) = tail x.step a := by
  let S := {ω | a ≤ read E x ω}
  have ms : MeasurableSet S := measurableSet_le measurable_const (h.measurable x)
  rw [tail_eq]
  split_ifs with le
  · have eq : (fun ω => ‖layer (read E x ω) a‖) = Sᶜ.indicator 1 := by
      ext ω
      simp only [layer,S,le,ite_true,Set.indicator,mem_compl_iff,mem_ofPred_eq,Pi.one_apply]
      split_ifs <;> norm_num
    rw [eq,integral_indicator_one ms.compl,measureReal_compl ms,probReal_univ,one,
      ← h.tail_mass hx one a]
  have eq : (fun ω => ‖layer (read E x ω) a‖) = S.indicator 1 := by
    ext ω
    simp only [layer,S,le,ite_false,Set.indicator,mem_ofPred_eq,Pi.one_apply]
    split_ifs <;> norm_num
  rw [eq,integral_indicator_one ms]
  exact h.tail_mass hx one a

end Law
end HeightGeometry.FlatLaw
