import FlatExpect

/-!
# The second moment

Multiply each signed level by the value of the variable.
This gives a nonnegative integrand. Its integral over the
probability space is a difference of cone pairings. Its
integral over the levels is the square of the variable.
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


omit h hx one top bot [CompleteMetricLattice L] [MeasurableSpace Ω] in
theorem bounded_indicator (A : L) (ω : Ω) : ‖pick(A,ω)‖ ≤ 1 := by
  simp [Set.indicator]
  split <;> simp

theorem layer_times (a : ℝ) :
    Integrable (fun ω => d(a,ω) * X ω) P ∧
    (∫ ω, d(a,ω) * X ω ∂P) =
      ⟪RealFiltration.indicator (x.step a),x⟫ - ⟪RealFiltration.indicator Z(a),x⟫ := by
  have hz : Z(a) ∈ D := by rw [step_zero]; split <;> assumption
  have int (S : L) : Integrable (fun ω => pick(S,ω) * X ω) P :=
    (h.integrable hx one top bot).bdd_mul
      (measurable_const.indicator (h.1 S)).aestronglyMeasurable
      (.of_forall (bounded_indicator (E := E) S))
  have eq : (fun ω => d(a,ω) * X ω) =ᵐ[P] (fun ω =>
      pick(x.step a,ω) * X ω - pick(Z(a),ω) * X ω) := by
    filter_upwards [h.layer_as_event hx one top bot a] with ω eq
    rw [eq,sub_mul]
  refine ⟨((int _).sub (int _)).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_sub (int _) (int _),
    h.expectation hx one top bot (hx a),h.expectation hx one top bot hz]

omit h hx one top bot in
theorem layer_sign (t a : ℝ) : ‖layer t a * t‖ = layer t a * t := by
  rw [Real.norm_eq_abs,abs_of_nonneg]
  unfold layer
  split_ifs <;> norm_num <;> linarith

theorem layer_square :
    Integrable (Function.uncurry (fun a ω => d(a,ω) * X ω)) (volume.prod P) := by
  have meas : Measurable (Function.uncurry (fun a ω => d(a,ω) * X ω)) :=
    (layer_measurable (h.measurable x)).mul ((h.measurable x).comp measurable_snd)
  rw [integrable_prod_iff meas.aestronglyMeasurable]
  refine ⟨.of_forall fun a => (h.layer_times hx one top bot a).1,?_⟩
  refine (x.integrable_inner_indicator_sub x).congr (.of_forall fun a => ?_)
  simp only [Function.uncurry_apply_pair,layer_sign]
  exact (h.layer_times hx one top bot a).2.symm

theorem square_integrable : Integrable (fun ω => X ω ^ 2) P := by
  refine (h.layer_square hx one top bot).integral_prod_right.congr (.of_forall fun ω => ?_)
  simp only [Function.uncurry_apply_pair,integral_mul_const,layer_int,pow_two]

theorem square : (∫ ω, X ω ^ 2 ∂P) = ‖x‖^2 := by
  have eq := integral_integral_swap (h.layer_square hx one top bot)
  simp_rw [integral_mul_const,layer_int] at eq
  simp only [sq]
  rw [← eq,← sq,← CatZeroCone.inner_self,inner_eq_lovasz,lovasz]
  exact integral_congr_ae (.of_forall fun a => (h.layer_times hx one top bot a).2)

end Law
end HeightGeometry.FlatLaw
