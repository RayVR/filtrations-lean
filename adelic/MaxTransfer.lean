import MeshError

/-!
# Comparison by expected maxima

The extra hypotheses on the two measures hold for variance
laws of adelic models. Positive linear support is used only
in the two variables that represent shift and random scale.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal
namespace HeightGeometry.Cuts
variable {G : ℝ → ℝ}
  (lines : ∀ t, 0 ≤ t → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ G t = a + t*b ∧
    ∀ s, 0 ≤ s → a + s*b ≤ G s)
  {h : ℝ} (pos : 0 < h)
local notation "t(" n ")" => (((n:ℕ):ℝ)*h)
local notation "d(" n ")" => ((G t((n+1)) - G t(n))/h)
local notation "c(" n ")" => (G t(n) - t(n)*d(n))
include lines

variable {ρ σ : ProbabilityMeasure ℝ≥0} {C : ℝ}
  (i : Integrable (fun v : ℝ≥0 => Real.sqrt (v:ℝ)) ρ)
  (j : Integrable (fun v : ℝ≥0 => Real.sqrt (v:ℝ)) σ)
  (ub : ∀ t : ℝ, 0 ≤ t → (∫ v : ℝ≥0, max t (Real.sqrt (v:ℝ)) ∂ρ) ≤
      C * ∫ v : ℝ≥0, max t (Real.sqrt (v:ℝ)) ∂σ)
local notation "s(" v ")" => (Real.sqrt ((v:ℝ≥0):ℝ))
local notation "read₀(" f ")" => (fun v : ℝ≥0 => f s(v))
local notation "price(" ρ "," f ")" => (∫ v : ℝ≥0, f s(v) ∂(ρ : ProbabilityMeasure ℝ≥0))
include pos i j ub

local notation "mean(" ρ ")" => (∫ v : ℝ≥0, (v:ℝ) ∂(ρ : ProbabilityMeasure ℝ≥0))
variable (m : mean(ρ) = 1) (l : mean(σ) = 1) (hc : 1 ≤ C)
  (f : Integrable (fun v : ℝ≥0 => G (Real.sqrt (v:ℝ))) ρ)
  (g : Integrable (fun v : ℝ≥0 => G (Real.sqrt (v:ℝ))) σ)

omit lines pos i j ub in
theorem integrated_error {f k : ℝ → ℝ} (a : ℝ) (m : mean(ρ) = 1)
    (u : Integrable read₀(f) ρ) (v : Integrable read₀(k) ρ)
    (bound : ∀ s, 0 ≤ s → |f s-k s| ≤ a*(1+s^2)) :
    |price(ρ,f)-price(ρ,k)| ≤ 2*a := by
  have l : Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ :=
    Integrable.of_integral_ne_zero (m.trans_ne one_ne_zero)
  have i : Integrable (fun v : ℝ≥0 => a * (1+(v:ℝ))) ρ :=
    ((integrable_const _).add l).const_mul _
  rw [← integral_sub u v,← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le i ?_) ?_
  · exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      simpa only [Real.sq_sqrt w.coe_nonneg] using bound s(w) (Real.sqrt_nonneg _)
  rw [integral_const_mul,integral_add (integrable_const _) l,integral_const,
    probReal_univ,one_smul,m]
  exact le_of_eq (by ring)

include m l hc f g in
theorem mesh_transfer (n : ℕ) (wide : 1 ≤ h*t(n)) :
    price(ρ,G) ≤ C * price(σ,G) + 2*h*G 1*(C+1) := by
  obtain ⟨k,mono,eq,last,a,b,u⟩ := max_polygon lines pos i j ub n
  let w (s : ℝ) := c(n)+k s
  have ia : Integrable read₀(w) ρ := (integrable_const _).add a
  have ib : Integrable read₀(w) σ := (integrable_const _).add b
  have e : price(ρ,w) ≤ C * price(σ,w) := by
    unfold w
    rw [integral_add (integrable_const _) a,integral_add (integrable_const _) b,
      integral_const,integral_const,probReal_univ,probReal_univ,one_smul,mul_add]
    exact add_le_add (le_mul_of_one_le_left (chord_bounds lines pos n).2.2.1 hc) u
  have y (s : ℝ) (hs : 0 ≤ s) : |w s-G s| ≤ h*G 1*(1+s^2) := by
    rw [mul_right_comm h]
    exact mesh_error lines pos wide mono eq last hs
  have r := (abs_le.mp (integrated_error _ m ia f y)).1
  have t := (abs_le.mp (integrated_error _ l ib g y)).2
  linarith only [r,e,mul_le_mul_of_nonneg_left t (zero_le_one.trans hc)]

include m l hc f g in
omit pos in
theorem max_transfer : price(ρ,G) ≤ C * price(σ,G) := by
  have lim : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun n : ℕ => (le_add_of_nonneg_right zero_le_one : (n:ℝ) ≤ n+1))
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have t := (((lim.const_mul 2).mul_const (G 1)).mul_const (C+1)).const_add
    (C * price(σ,G))
  rw [mul_zero,zero_mul,zero_mul,add_zero] at t
  apply ge_of_tendsto' t
  intro n
  apply mesh_transfer lines (by positivity) i j ub m l hc f g ((n+1)^2)
  push_cast
  apply le_of_eq
  field_simp

end HeightGeometry.Cuts
