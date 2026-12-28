import SupportSphere

/-!
# Exclusion of directions with nonpositive constant coordinate

Test every linear form after subtraction of n times the
constant. Its positive part vanishes in mean on the model.
On the nonpositive hemisphere it can only increase.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology MeasureTheory

namespace HeightGeometry.Joins
variable {I J X : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype X]
  {L : Type*} [Lattice L] [MetricLattice L]

local notation "Vec" => (X → ℝ)
local notation "Dir" => (Subtype (· ∈ Metric.sphere (0 : X → ℝ) 1))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem tail_price {f : Ω → ℝ} (hf : Integrable f P) :
    Tendsto (fun n : ℕ => ∫ ω, max 0 (f ω - n) ∂P) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence (fun ω => max 0 (f ω))
    (fun n => ((integrable_const _).sup (hf.sub (integrable_const _))).aestronglyMeasurable)
    ((integrable_const _).sup hf) (fun n => ?_) ?_
  · refine .of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le_max le_rfl (sub_le_self _ (Nat.cast_nonneg _))
  refine .of_forall fun ω => tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (f ω))]
    with n hn
  exact (max_eq_left (sub_nonpos.mpr hn)).symm

variable {e : X → ℝ} {Y : Ω → X → ℝ} {μ : Measure (Subtype (· ∈ Metric.sphere (0 : X → ℝ) 1))}
  [IsFiniteMeasure μ] (iy : ∀ x, Integrable (fun ω => x ⬝ᵥ Y ω) P)
  (anchor : ∀ ω, e ⬝ᵥ Y ω = 1)
  (matchH : ∀ x : X → ℝ, (∫ z, max 0 (x ⬝ᵥ z.val) ∂μ) = ∫ ω, max 0 (x ⬝ᵥ Y ω) ∂P)
include iy anchor matchH

theorem nonpositive_halfspace (x : Vec) : ∀ᵐ z ∂μ, e ⬝ᵥ z.val ≤ 0 → x ⬝ᵥ z.val ≤ 0 := by
  let S : Set Dir := {z | e ⬝ᵥ z.val ≤ 0}
  have hs : MeasurableSet S :=
    measurableSet_le (continuous_const.dotProduct continuous_subtype_val).measurable measurable_const
  let F (v : Vec) (z : Dir) := max 0 (v ⬝ᵥ z.val)
  let _ : CompactSpace Dir := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have good (v : Vec) : Integrable (F v) μ :=
    (hinge (evaluate X) v).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have nn : 0 ≤ᵐ[μ] S.indicator (F x) :=
    .of_forall fun z => Set.indicator_nonneg (fun _ _ => le_max_left _ _) _
  have eq : (∫ z, S.indicator (F x) z ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae nn)
    refine ge_of_tendsto (tail_price (iy x)) (.of_forall fun n => ?_)
    have cost := matchH (x-(n:ℝ) • e)
    simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,anchor,mul_one] at cost
    rw [← cost]
    have i := good (x-(n:ℝ) • e)
    simp only [F,sub_dotProduct,smul_dotProduct,smul_eq_mul] at i
    refine integral_mono ((good x).indicator hs) i fun z => ?_
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      apply max_le_max le_rfl
      linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (show e ⬝ᵥ z.val ≤ 0 from hz)]
    rw [indicator_of_notMem hz]
    exact le_max_left _ _
  have e0 := (integral_eq_zero_iff_of_nonneg_ae nn ((good x).indicator hs)).mp eq
  filter_upwards [e0] with z hz
  intro cond
  rw [indicator_of_mem (show z ∈ S from cond)] at hz
  exact (le_max_right _ _).trans_eq hz

theorem positive_direction : ∀ᵐ z ∂μ, 0 < e ⬝ᵥ z.val := by
  classical
  let v (i : X) : Vec := Pi.single i 1
  have low := ae_all_iff.mpr fun i => nonpositive_halfspace iy anchor matchH (v i)
  have high := ae_all_iff.mpr fun i => nonpositive_halfspace iy anchor matchH (-v i)
  filter_upwards [low,high] with z l h
  by_contra! he
  have zero : z.val = 0 := by
    ext i
    have a := l i he
    have b := h i he
    simp only [v,neg_dotProduct,single_dotProduct,one_mul] at a b
    exact le_antisymm a (neg_nonpos.mp b)
  have norm := mem_sphere_zero_iff_norm.mp z.property
  rw [zero,norm_zero] at norm
  exact zero_ne_one norm

end HeightGeometry.Joins
