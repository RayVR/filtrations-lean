import FlatLayer

/-!
# A first moment with an event

The integral of the random variable on an event equals
the cone pairing of the filtration with that indicator.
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
open scoped CatZeroCone

namespace Law
variable (h : Law D P E) (hx : x.StepsIn D) (one : val (⊤ : L) = 1)
  (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
include h hx one top bot
local notation "X" => read E x
local notation "d(" a "," ω ")" => layer (read E x (ω)) (a)
local notation "pick(" A "," ω ")" => Set.indicator (E (A)) (1 : Ω → ℝ) (ω)
local notation "Z(" a ")" => RealFiltration.step (0 : RealFiltration L) (a)

theorem layer_product :
    Integrable (fun z : ℝ × Ω => d(z.1,z.2)) (volume.prod P) := by
  rw [integrable_prod_iff (layer_measurable (h.measurable x)).aestronglyMeasurable]
  exact ⟨.of_forall (h.layer_integrable hx one top bot),
    x.integrable_tail.congr (.of_forall fun a => (h.layer_norm hx one a).symm)⟩

theorem integrable : Integrable X P :=
  (h.layer_product hx one top bot).integral_prod_right.congr
    (.of_forall fun ω => layer_int (X ω))

private theorem on_event (ha : A ∈ D) (a : ℝ) :
    (∫ ω, pick(A,ω) * d(a,ω) ∂P) = val (A ⊓ x.step a) - val (A ⊓ Z(a)) := by
  have hz : Z(a) ∈ D := by rw [step_zero]; split <;> assumption
  have eq : (fun ω => pick(A,ω) * d(a,ω)) =ᵐ[P] fun ω =>
      (E A ∩ E (x.step a)).indicator 1 ω - (E A ∩ E Z(a)).indicator 1 ω := by
    filter_upwards [h.layer_as_event hx one top bot a] with ω w
    rw [w]
    simp only [Set.indicator,mem_inter_iff,Pi.one_apply]
    split_ifs <;> simp_all only [one_mul,zero_mul,sub_zero,sub_self] <;> grind
  have ind (B) : Integrable ((E A ∩ E B).indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator ((h.1 A).inter (h.1 B))
  rw [integral_congr_ae eq,integral_sub (ind _) (ind _),
    integral_indicator_one ((h.1 A).inter (h.1 _)),integral_indicator_one ((h.1 A).inter (h.1 _)),
    h.2 A ha _ (hx a),h.2 A ha _ hz]

theorem expectation (ha : A ∈ D) :
    (∫ ω, pick(A,ω) * X ω ∂P) = ⟪RealFiltration.indicator A,x⟫ := by
  have ht : Integrable (Function.uncurry (fun a ω => pick(A,ω) * d(a,ω))) (volume.prod P) := by
    refine (h.layer_product hx one top bot).bdd_mul (c := 1)
      ((measurable_const.indicator (h.1 A)).comp measurable_snd).aestronglyMeasurable ?_
    exact .of_forall fun z => by simp [Set.indicator]; split <;> simp
  have eq := integral_integral_swap ht
  simp_rw [integral_const_mul,layer_int] at eq
  rw [← eq,inner_indicator_eq_lovasz_val_inf,lovasz]
  exact integral_congr_ae (.of_forall (h.on_event hx one top bot ha))

end Law
end HeightGeometry.FlatLaw
