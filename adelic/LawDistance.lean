import ExponentialGap
import FlatSquare

/-!
# A coupling of two filtration laws

Two filtrations have a common probability representation.
The squared distance is the second moment of the difference.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set CatZeroCone
open scoped NNReal RealInnerProductSpace CatZeroCone
universe u
namespace HeightGeometry.FlatLaw
variable {L : Type*} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : L → Set Ω} (h : Law D P E)
  (one : val (⊤ : L) = 1) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
  {x y : RealFiltration L} (hx : x.StepsIn D) (hy : y.StepsIn D)
  (hz : (x ∔ y).StepsIn D)
local notation "X" => read E x
local notation "Y" => read E y
include h one top bot hx hy hz

theorem Law.diff_square :
    Integrable (fun ω => (X ω - Y ω)^2) P ∧
    (∫ ω, (X ω - Y ω)^2 ∂P) = dist x y ^ 2 := by
  let s (ω) := 2 * (X ω)^2 + 2 * (Y ω)^2 - (read E (x ∔ y) ω)^2
  have eq : s =ᵐ[P] (fun ω => (X ω - Y ω)^2) := by
    filter_upwards [h.add hx hy hz one] with ω e
    dsimp only [s]
    rw [e]
    ring
  have a := (h.square_integrable hx one top bot).const_mul (2:ℝ)
  have b := (h.square_integrable hy one top bot).const_mul (2:ℝ)
  have c := h.square_integrable hz one top bot
  refine ⟨((a.add b).sub c).congr eq,?_⟩
  rw [← integral_congr_ae eq]
  unfold s
  erw [integral_sub (a.add b) c,integral_add a b,integral_const_mul,integral_const_mul,
    h.square hx one top bot,h.square hy one top bot,h.square hz one top bot,
    dist_sq_eq x y,norm_coneAdd_sq]
  ring

omit h one top bot hx hy hz in
theorem cos_int {x : Ω → ℝ} (h : Measurable x) :
    Integrable (fun ω => Real.cos (x ω)) P :=
  (integrable_const (1:ℝ)).mono' h.cos.aestronglyMeasurable
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

theorem Law.cos_dist (u : ℝ) :
    |(∫ ω, Real.cos (u * X ω) ∂P) - ∫ ω, Real.cos (u * Y ω) ∂P| ≤
      |u| * dist x y := by
  obtain ⟨i,e⟩ := h.diff_square one top bot hx hy hz
  have a := cos_int (P := P) ((h.measurable x).const_mul u)
  have b := cos_int (P := P) ((h.measurable y).const_mul u)
  have le := Mixture.mean_square_le (a.sub b) (i.const_mul (u^2)) (fun ω => by
    have h' := Real.abs_cos_sub_cos_le (u*X ω) (u*Y ω)
    rw [← mul_sub] at h'
    simpa only [sq_abs,mul_pow,Pi.sub_apply] using! pow_le_pow_left₀ (abs_nonneg _) h' 2)
  erw [integral_sub a b,integral_const_mul,e] at le
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) dist_nonneg)
  rw [sq_abs,mul_pow,sq_abs]
  exact le

omit h one top bot hx hy hz in
theorem paired_law {L : Type u} [CompleteMetricLattice L] (x y : RealFiltration L)
    (one : val (⊤ : L) = 1) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω)
      (D : Sublattice L) (E : L → Set Ω),
      Law D P E ∧ ⊤ ∈ D ∧ ⊥ ∈ D ∧ x.StepsIn D ∧ y.StepsIn D ∧ (x ∔ y).StepsIn D := by
  have e : Splits x y 0 := by simp [Splits]
  obtain ⟨K,k,a,b,_⟩ := e.exists_isFlat
  obtain ⟨D,d,_,c⟩ := k.exists_isDistributive
  have t : ⊤ ∈ D := by simpa only [step_zero,le_refl,ite_true] using! c _ k.zero_mem 0
  have s : ⊥ ∈ D := by simpa [step_zero,not_le.mpr one_pos] using! c _ k.zero_mem 1
  obtain ⟨Ω,m,P,E,r⟩ := representation d t s one
  exact ⟨Ω,m,P,D,E,r,t,s,c _ a,c _ b,c _ (k.coneAdd_mem a b)⟩

end HeightGeometry.FlatLaw
