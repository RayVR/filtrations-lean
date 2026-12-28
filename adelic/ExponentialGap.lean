import ArrayLimit

/-!
# Equality in the exponential mean inequality

A quantitative version of strict convexity aligns two
random scales. The tests need only three Laplace limits.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]

theorem mean_square_le {x y : Ω → ℝ} (hx : Integrable x P)
    (hy : Integrable y P) (h : ∀ ω, x ω ^ 2 ≤ y ω) :
    (∫ ω, x ω ∂P)^2 ≤ ∫ ω, y ω ∂P := by
  let m := ∫ ω, x ω ∂P
  have e := integral_mono ((hx.const_mul (2*m)).sub (integrable_const (m^2))) hy
    (fun ω => (show 2*m*x ω - m^2 ≤ y ω by nlinarith [h ω,sq_nonneg (x ω - m)]))
  erw [integral_sub (hx.const_mul (2*m)) (integrable_const (m^2)),
    integral_const_mul,integral_const,probReal_univ,one_smul] at e
  unfold m at e
  linarith only [e]

private theorem exp_gap_aux (u v a b : ℝ) (pos : 0 ≤ a) (le : a ≤ b) (one : a+b=1) :
    a * (exp u - exp v)^2 ≤ a * exp (2*u) + b * exp (2*v) - exp (2*(a*u+b*v)) := by
  have e := convexOn_exp.2 (Set.mem_univ (u+v)) (Set.mem_univ (2*v))
    (by positivity : 0 ≤ 2*a) (sub_nonneg.mpr le) (by linarith)
  simp only [smul_eq_mul] at e
  have twice (x : ℝ) : exp (2*x) = exp x ^ 2 := by rw [two_mul,exp_add,sq]
  rw [show 2*a*(u+v)+(b-a)*(2*v) = 2*(a*u+b*v) by ring,exp_add,twice v] at e
  rw [twice u,twice v]
  linarith only [e]

theorem exp_gap (u v a b : ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b) (one : a+b=1) :
    min a b * (exp u - exp v)^2 ≤ a * exp (2*u) + b * exp (2*v) - exp (2*(a*u+b*v)) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    exact exp_gap_aux u v a b pa h one
  rw [min_eq_right h,← neg_sq,neg_sub,add_comm (a * _),add_comm (a*u)]
  exact exp_gap_aux v u b a pb h ((add_comm b a).trans one)

theorem gap_limit (x y z : ℕ → Ω → ℝ)
    (ix : ∀ k, Integrable (x k) P) (iy : ∀ k, Integrable (y k) P)
    (sx : ∀ k, Integrable (fun ω => x k ω ^ 2) P)
    (sy : ∀ k, Integrable (fun ω => y k ω ^ 2) P) (iz : ∀ k, Integrable (z k) P)
    {a b : ℝ} (pa : 0 < a) (pb : 0 < b) (one : a+b=1)
    (bound : ∀ k ω, min a b * (x k ω - y k ω)^2 ≤
      a * (x k ω)^2 + b * (y k ω)^2 - z k ω)
    {l : ℝ}
    (ex : Tendsto (fun k => ∫ ω, x k ω ^ 2 ∂P) atTop (𝓝 l))
    (ey : Tendsto (fun k => ∫ ω, y k ω ^ 2 ∂P) atTop (𝓝 l))
    (ez : Tendsto (fun k => ∫ ω, z k ω ∂P) atTop (𝓝 l)) :
    Tendsto (fun k => ∫ ω, ‖(x k ω:ℂ) - (y k ω:ℂ)‖ ∂P) atTop (𝓝 0) := by
  have pos := lt_min pa pb
  have e := ((((ex.const_mul a).add (ey.const_mul b)).sub ez).div_const (min a b)).sqrt
  rw [← add_mul,one,one_mul,sub_self,zero_div,Real.sqrt_zero] at e
  simp only [← Complex.ofReal_sub,Complex.norm_real]
  refine squeeze_zero (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) e
  have r := (sx k).const_mul a
  have s := (sy k).const_mul b
  have hv := (((r.add s).sub (iz k)).div_const (min a b))
  have le := mean_square_le ((ix k).sub (iy k)).norm hv (fun ω => by
    rw [Real.norm_eq_abs,sq_abs]
    exact (le_div_iff₀' pos).mpr (bound k ω))
  erw [integral_div,integral_sub (r.add s) (iz k),integral_add r s,
    integral_const_mul,integral_const_mul] at le
  exact Real.le_sqrt_of_sq_le le

end HeightGeometry.Mixture
