import HeightPencil
import HeightCriterion

/-!
# Simultaneous variation of the depth, place and observation

The ratio of the local depth in logarithmic units to the
height bound controls the difference between the local and
global pairings. The two weights can vary with the depth.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

open HeightGeometry

/-- The height bounds are multiples of a common scale M. The
quantity W is the local depth in logarithmic units. -/
theorem prime_error {x y : A} (v : HeightOneSpectrum (𝓞 F)) {r : ℝ≥0}
    {a b M : ℝ} (depth : 0 < (r : ℝ)) (ha : 0 ≤ a) (size : 0 < M)
    (hy : HeightLE y (b*M)) (hx : HeightLE x (a*M)) :
    let W := v.normalizedLogNorm * r
    v.pairing.pair y (r • x) / r ≤
      ⟪y,x⟫ + b / (W / M) + ‖y‖ * Real.sqrt (2*a / (W / M)) := by
  intro W
  have wp : 0 < W := mul_pos v.normalizedLogNorm_pos depth
  have h := contact_budget {v} (fun _ => r) hy hx
  simp only [Finset.sum_singleton,weight,contact,CatZeroCone.inner_smul_right] at h
  have sq : Real.sqrt (2*W*(a*M)) = W * Real.sqrt (2*a / (W/M)) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  have eq : b*M = W * (b/(W/M)) := by field_simp
  change _ ≤ b*M + ‖y‖ * Real.sqrt (2*W*(a*M)) at h
  rw [eq,sq] at h
  rw [div_le_iff₀ depth]
  apply le_of_mul_le_mul_left _ v.normalizedLogNorm_pos
  unfold W at *
  linarith only [h]


variable {J : Type*} {l : Filter J}
  {s : J → OnePoint F} {v : J → HeightOneSpectrum (𝓞 F)} {r : J → ℝ≥0} {M : J → ℝ}

theorem depth_positive (size : ∀ᶠ i in l, 0 < M i)
    (escape : Tendsto (fun i => (v i).normalizedLogNorm * r i / M i) l atTop) :
    ∀ᶠ i in l, 0 < (r i : ℝ) := by
  filter_upwards [size,escape.eventually (eventually_gt_atTop 0)] with i hm he
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hm).mp he)
    (v i).normalizedLogNorm_pos.le

theorem prime_limit_of_bounds (a : Ω ∈ hnClosure A) (b : Ψ ∈ hnClosure A)
    (points : Tendsto s l cofinite) (size : ∀ᶠ i in l, 0 < M i)
    (escape : Tendsto (fun i => (v i).normalizedLogNorm * r i / M i) l atTop)
    {B C : ℝ} (nn : 0 ≤ C)
    (hy : ∀ᶠ i in l, HeightLE (Ω.fibre (s i)) (B * M i))
    (hx : ∀ᶠ i in l, HeightLE (Ψ.fibre (s i)) (C * M i)) :
    Tendsto (fun i => (v i).pairing.pair (Ω.fibre (s i)) (r i • Ψ.fibre (s i)) / r i)
      l (𝓝 ⟪Ω,Ψ⟫) := by
  have pos := depth_positive size escape
  have inner := (closure_inner (by
    intro I _ ν z s off t le
    exact adelic_full_contact z off le) a b).comp points
  have err := (inner.add (escape.const_div_atTop B)).add
    (((escape.const_div_atTop (2*C)).sqrt).const_mul ‖Ω‖)
  rw [Real.sqrt_zero,mul_zero,add_zero,add_zero] at err
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' inner err ?_ ?_
  · filter_upwards [pos] with i hr
    rw [le_div_iff₀ hr,mul_comm]
    exact (CatZeroCone.inner_smul_right ..).symm.le.trans
      ((v i).pairing.inner_le_pairing ..)
  filter_upwards [pos,size,hy,hx] with i hr hm hb hc
  have upper := prime_error (v i) hr nn hm hb hc
  dsimp only at upper
  rw [norm_fibre] at upper
  exact upper

end JetGeometry
