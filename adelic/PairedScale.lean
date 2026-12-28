import CutSupport

/-!
# How a symmetric submodular cut responds to a random scale

Fix the scores x and displacements y. Evaluate the cut integral
in both directions. A supporting line at one gives a lower bound
at every scale. Support at the actual scale gives the upper bound.
-/

noncomputable section
open Finset MeasureTheory
namespace HeightGeometry.Cuts
variable {I : Type} [DecidableEq I] {c : Finset I → ℝ}
  (null : c ∅ = 0)
  (sub : ∀ a b, c (a ∪ b) + c (a ∩ b) ≤ c a + c b)
  (x y : I → ℝ)
local notation "up(" S "," x "," t ")" => (Finset.filter (fun i => t < x i) S)

variable [Fintype I] (zero : c univ = 0)
open Bases
local notation "lev(" c "," x ")" => (fun t : ℝ => c up(univ,x,t))
local notation "price(" c "," x ")" => (∫ t : ℝ, c up(univ,x,t))
local notation "at₀(" w "," x ")" => (fun t : ℝ => ∑ i : I, w i * jump (x i) t)
local notation "form(" w "," x ")" => (∑ i : I, w i * x i)

variable (sym : ∀ a, c aᶜ = c a)
local notation "sum₀(" x "," y "," s ")" => (fun i => x i + (s:ℝ) * y i)
local notation "g(" c "," x "," y "," s ")" =>
  (price(c,sum₀(x,y,s)) + price(c,sum₀(x,y,(-s))))


open scoped NNReal
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "μ" => (ρ : Measure ℝ≥0)
local notation "s(" v ")" => (Real.sqrt (v:ℝ))
local notation "r" => (∫ v : ℝ≥0, s(v) ∂ρ)
local notation "e" => (∫ v : ℝ≥0, max 1 s(v) ∂ρ)


include null sub zero sym in
theorem pair_control (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ g(c,x,y,u) ∧ g(c,x,y,u) ≤ max 1 u * g(c,x,y,1) := by
  obtain ⟨a,b,h,l,m⟩ := pair_support null sub x y zero sym u
  refine ⟨(abs_nonneg _).trans (l _),?_⟩
  rw [h]
  have p := le_max_left (1:ℝ) u
  have q := le_max_right (1:ℝ) u
  apply le_trans _ (mul_le_mul_of_nonneg_left m (zero_le_one.trans p))
  rw [mul_add]
  exact add_le_add ((le_abs_self a).trans (le_mul_of_one_le_left (abs_nonneg _) p))
    ((mul_le_mul_of_nonneg_left (le_abs_self b) hu).trans
      (mul_le_mul_of_nonneg_right q (abs_nonneg _)))

include null sub zero sym in
theorem compare_pair (i : Integrable (fun v : ℝ≥0 => s(v)) ρ) (le : r ≤ 1)
    (h : Integrable (fun v : ℝ≥0 => g(c,x,y,s(v))) ρ) :
    r * g(c,x,y,1) ≤ (∫ v : ℝ≥0, g(c,x,y,s(v)) ∂ρ) ∧
      (∫ v : ℝ≥0, g(c,x,y,s(v)) ∂ρ) ≤ e * g(c,x,y,1) := by
  constructor
  · obtain ⟨a,b,h₁,l,m⟩ := pair_support null sub x y zero sym 1
    have pos : 0 ≤ a := by linarith only [neg_le_abs a,le_abs_self b,h₁,m]
    have u : Integrable (fun v : ℝ≥0 => a + s(v)*b) μ :=
      (integrable_const a).add (i.mul_const b)
    apply le_trans _ (integral_mono u h (fun v => (le_abs_self _).trans (l s(v))))
    rw [integral_add (integrable_const _) (i.mul_const b),integral_mul_const,
      integral_const,probReal_univ,one_smul,h₁,one_mul,mul_add]
    exact add_le_add_left (mul_le_of_le_one_left pos le) _
  have k : Integrable (fun v : ℝ≥0 => max 1 s(v)) μ := (integrable_const _).sup i
  rw [← integral_mul_const]
  exact integral_mono h (k.mul_const _) fun v =>
    (pair_control null sub x y zero sym s(v) (Real.sqrt_nonneg _)).2

end HeightGeometry.Cuts
