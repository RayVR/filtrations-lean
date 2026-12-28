import RayTransform

/-!
# A left or right limit from Laplace data

The transform determines the density almost everywhere.
A one-sided limit specifies the value at a jump.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal
namespace HeightGeometry.Quadrant

variable {f g : ℝ → ℝ} {a b : ℝ}
local notation "E(" a "," x ")" => (Real.exp (-(a*x)))
local notation "half" => (volume.restrict (Ioi (0:ℝ)))

local notation "W(" a ")" => (Set.indicator (Ioi (0:ℝ)) (fun x => E(a,x)))

open HalfLine
theorem ray_unique (h : HalfLine f) (k : HalfLine g)
    (eq : ∀ a, 0 < a → laplace f a = laplace g a) : f =ᵐ[volume] g := by
  have e : mgf id (weighted f) =ᶠ[𝓝 0] mgf id (weighted g) := by
    filter_upwards [eventually_lt_nhds (by norm_num : (0:ℝ) < 1)] with t lt
    rw [h.transform,k.transform,eq _ (sub_pos.mpr lt)]
  have fe := h.finite
  have ge := k.finite
  have u : weighted f = weighted g := by
    apply Lines.measure_moments h.exponential k.exponential
    intro n
    have l := e.iteratedDeriv_eq n
    rw [iteratedDeriv_mgf_zero (Lines.exponential_interior h.exponential (by norm_num)),
      iteratedDeriv_mgf_zero (Lines.exponential_interior k.exponential (by norm_num))] at l
    exact l
  have ae := (withDensity_eq_iff_of_sigmaFinite
    h.density_meas.coe_nnreal_ennreal.aemeasurable
    k.density_meas.coe_nnreal_ennreal.aemeasurable).mp u
  filter_upwards [ae] with x hx
  have q : density f x = density g x := ENNReal.coe_injective hx
  apply mul_left_cancel₀ (exp_pos (-x)).ne'
  rw [← h.density_eq,← k.density_eq,q]

theorem open_hits {s : Set ℝ} (op : IsOpen s) (nonempty : s.Nonempty)
    (e : f =ᵐ[volume] g) : ∃ y ∈ s, f y = g y := by
  by_contra! none
  have nul := measure_mono_null (show s ⊆ {x | ¬ f x = g x} from none) (ae_iff.mp e)
  exact (op.measure_pos volume nonempty).ne' nul

theorem frequent_side {s : Set ℝ} (op : IsOpen s) (z : a ∈ closure s) (e : f =ᵐ[volume] g) :
    ∃ᶠ y in 𝓝[s] a, f y = g y := by
  intro no
  obtain ⟨u,h,k,c⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp no)
  obtain ⟨y,hy,p⟩ := open_hits (k.inter op) (mem_closure_iff.mp z u k c) e
  exact h y hy.1 hy.2 p

end HeightGeometry.Quadrant
