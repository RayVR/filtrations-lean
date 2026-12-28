import SupportSphere

/-!
# A probability law from the positive parts of affine forms

The difference of two calls converges to the indicator of a
closed half-line. This includes any mass at the endpoint.
Characteristic functions then identify the joint law.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology MeasureTheory

namespace HeightGeometry.Joins
variable {I J X : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype X]
  {L : Type*} [Lattice L] [MetricLattice L]

local notation "Vec" => (X → ℝ)
local notation "Dir" => (Subtype (· ∈ Metric.sphere (0 : X → ℝ) 1))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem call_tail {f : Ω → ℝ} (hf : Measurable f) (i : Integrable f P) (a : ℝ) :
    Tendsto (fun n : ℕ =>
      (∫ ω, max 0 (n*(f ω-a)+1) ∂P) - ∫ ω, max 0 (n*(f ω-a)) ∂P)
      atTop (𝓝 (P.real {ω | a ≤ f ω})) := by
  have eq (n : ℕ) :
      (∫ ω, max 0 (n*(f ω-a)+1) ∂P) - (∫ ω, max 0 (n*(f ω-a)) ∂P) =
      ∫ ω, max 0 (n*(f ω-a)+1)-max 0 (n*(f ω-a)) ∂P := by
    have inx := (i.sub (integrable_const a)).const_mul (n:ℝ)
    exact (integral_sub ((integrable_const _).sup (inx.add (integrable_const _)))
      ((integrable_const _).sup inx)).symm
  simp_rw [eq]
  rw [← integral_indicator_one (measurableSet_le measurable_const hf)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => by fun_prop) (integrable_const _) (fun n => ?_) ?_
  · refine .of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  refine .of_forall fun ω => ?_
  by_cases h : a ≤ f ω
  · rw [indicator_of_mem (show ω ∈ {w | a ≤ f w} from h),Pi.one_apply]
    apply tendsto_const_nhds.congr
    intro n
    have nn := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h)
    rw [max_eq_right nn,max_eq_right (by linarith only [nn])]
    ring
  rw [indicator_of_notMem (show ω ∉ {w | a ≤ f w} from h)]
  refine tendsto_const_nhds.congr' ?_
  have lim := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg
    (sub_neg.mpr (lt_of_not_ge h))
  filter_upwards [lim.eventually (eventually_le_atBot (-1))] with n le
  rw [max_eq_left (show (n:ℝ)*(f ω-a)+1 ≤ 0 by linarith only [le]),
    max_eq_left (by linarith only [le]),sub_zero]

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
  {Y : Ω → X → ℝ} {Z : S → X → ℝ} {e : X → ℝ}

theorem same_projections (hz : Measurable Z) (hy : Measurable Y)
    (iz : ∀ x, Integrable (fun z => x ⬝ᵥ Z z) ν) (iy : ∀ x, Integrable (fun ω => x ⬝ᵥ Y ω) P)
    (ez : ∀ᵐ z ∂ν, e ⬝ᵥ Z z = 1) (ey : ∀ ω, e ⬝ᵥ Y ω = 1)
    (matchH : ∀ x : Vec, (∫ z, max 0 (x ⬝ᵥ Z z) ∂ν) = ∫ ω, max 0 (x ⬝ᵥ Y ω) ∂P)
    (x : Vec) :
    ν.map (fun z => x ⬝ᵥ Z z) = P.map (fun ω => x ⬝ᵥ Y ω) := by
  have equal (n : ℕ) (a b : ℝ) :
      (∫ z, max 0 (n*(x ⬝ᵥ Z z-a)+b) ∂ν) = ∫ ω, max 0 (n*(x ⬝ᵥ Y ω-a)+b) ∂P := by
    have eq := matchH ((n:ℝ) • (x-a • e)+b • e)
    simp only [add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,ey,mul_one] at eq
    refine Eq.trans ?_ eq
    apply integral_congr_ae
    filter_upwards [ez] with z h
    rw [h,mul_one,mul_one]
  have mz : Measurable (fun z => x ⬝ᵥ Z z) := by unfold dotProduct; fun_prop
  have my : Measurable (fun ω => x ⬝ᵥ Y ω) := by unfold dotProduct; fun_prop
  apply Measure.ext_of_Ici
  intro a
  rw [Measure.map_apply mz measurableSet_Ici,Measure.map_apply my measurableSet_Ici]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top P _)).mp
  have l := call_tail mz (iz x) a
  have zero (n : ℕ) := equal n a 0
  simp only [add_zero] at zero
  simp_rw [equal,zero] at l
  exact tendsto_nhds_unique l (call_tail my (iy x) a)

theorem joint_distribution (hz : Measurable Z) (hy : Measurable Y)
    (same : ∀ x : Vec, ν.map (fun z => x ⬝ᵥ Z z) = P.map (fun ω => x ⬝ᵥ Y ω)) :
    ν.map Z = P.map Y := by
  classical
  apply Measure.ext_of_charFunDual
  funext φ
  let v := fun i => φ (Pi.single i 1)
  have point (y : Vec) : φ y = v ⬝ᵥ y :=
    (dual_coordinates φ y).trans (dotProduct_comm ..)
  have eq : (ν.map Z).map φ = (P.map Y).map φ := by
    rw [Measure.map_map φ.continuous.measurable hz,Measure.map_map φ.continuous.measurable hy]
    simp only [Function.comp_def,point]
    exact same _
  have e := congrArg (fun m : Measure ℝ => charFunDual m (ContinuousLinearMap.id ℝ ℝ)) eq
  simp only [charFunDual_map] at e
  exact e

end HeightGeometry.Joins
