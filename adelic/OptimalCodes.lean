import CubePrice
import MaxCode

/-!
# A single parity equation suffices for every comparison in one frame

For each constant C the same test applies to every number of rows
and columns, over every modulus. There is no restriction on shifts.
-/

noncomputable section
open NumberField MeasureTheory ProbabilityTheory Discrete Gaussian Filter Topology
open scoped NNReal
namespace HeightGeometry.Cuts
open Tower
local notation "Sites" => (Site → ℝ)
local notation "law₀" => SiteLaw.law
local notation "bit(" i ")" => ((2,(i:ℕ)) : Site)
local notation "q₀" => (SiteLaw.weight bit(0))
local notation "γ₀" => (gaussianReal 0 q₀)
local notation "m₀" => (∫ z : ℝ, |z| ∂γ₀)
local notation "X(" i ")" => (fun ω : Sites => |ω bit(i)|)
local notation "a₀(" n "," ω ")" => ((n:ℝ)⁻¹ * ∑ i : Fin n, |ω bit(Fin.val i)|)
local notation "a₁(" n ")" => (fun ω : Sites => a₀(n,ω))
local notation "err(" n ")" => (Real.sqrt (((q₀:ℝ)-m₀^2)/(n:ℝ)))

local notation "W" => ((Site →₀ ℝ) × ℝ)
local notation "cells(" n ")" => (Bool ⊕ (Fin n → Bool))
local notation "sign₀(" b ")" => (cond b (1:ℝ) (-1))
variable (n : ℕ) (t : ℝ)

variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (ρ : ProbabilityMeasure ℝ≥0) (law : FrameLaw A (Frame.rescaled ρ))
local notation "μ" => (ρ : Measure ℝ≥0)
local notation "samples" => (ℝ≥0 × Sites)
local notation "P" => (Measure.prod μ law₀)
local notation "s(" v ")" => (Real.sqrt ((v:ℝ≥0):ℝ))
local notation "r" => (∫ v : ℝ≥0, s(v) ∂ρ)
local notation "M₀(" ρ "," t ")" =>
  (∫ v : ℝ≥0, max t s(v) ∂(ρ : ProbabilityMeasure ℝ≥0))
local notation "row(" J ")" => (Matrix.of fun (_ : Unit) (_ : J) => (1:𝓞 F))
local notation "parity(" A "," n "," t ")" =>
  (arithmeticSweep A row(cells(n)) 2 (fun _ => 1) (cubeScores n t))
local notation "cost(" n "," t "," x ")" =>
  (max (m₀*t) (s((Prod.fst (x:samples))) * a₀(n,(Prod.snd (x:samples)))))
local notation "unit₀" => (2*Real.log 2)
local notation "unit₁" => (2*Real.log 2 * m₀)

variable (B : AdelicModel F) (σ : ProbabilityMeasure ℝ≥0)
  (law' : FrameLaw B (Frame.rescaled σ)) {C : ℝ}
variable (comp : ∀ t : ℝ, 0 ≤ t → (∫ v : ℝ≥0, max t (Real.sqrt (v:ℝ)) ∂ρ) ≤
      C * ∫ v : ℝ≥0, max t (Real.sqrt (v:ℝ)) ∂σ)
local notation "sw(" A "," p "," d "," g "," z ")" =>
  (arithmeticSweep A p d (fun _ => g) z)

include law in
theorem max_bounds (ht : 0 ≤ t) : t ≤ M₀(ρ,t) ∧ M₀(ρ,t) ≤ t+1 := by
  obtain ⟨σ,i,_,h⟩ := Frame.frame_exists A
  obtain rfl := Frame.variance_unique A law h
  have j := root_integrable i
  have k : Integrable (fun v : ℝ≥0 => max t s(v)) μ := (integrable_const _).sup j
  have a := integral_mono (integrable_const t) k fun v => le_max_left _ _
  have b := integral_mono k ((integrable_const t).add j) fun v =>
    max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (le_add_of_nonneg_left ht)
  simp only [Pi.add_apply,integral_add (integrable_const _) j,integral_const,probReal_univ,
    one_smul] at a b
  exact ⟨a,b.trans (add_le_add_right (mean_scale A ρ law).2.1 _)⟩

include law law' comp in
theorem compare_ge_one : 1 ≤ C := by
  have c : 0 < C := pos_of_mul_pos_left
    (zero_lt_one.trans_le ((max_bounds 1 A ρ law zero_le_one).1.trans (comp 1 zero_le_one)))
    (zero_le_one.trans (max_bounds 1 B σ law' zero_le_one).1)
  by_contra! l
  let u := (C+1)/(1-C)
  have p : 0 < 1-C := sub_pos.mpr l
  have q : 0 ≤ u := by unfold u; positivity
  have x := (max_bounds u A ρ law q).1.trans ((comp u q).trans
    (mul_le_mul_of_nonneg_left (max_bounds u B σ law' q).2 c.le))
  have e : u*(1-C) = C+1 := div_mul_cancel₀ _ p.ne'
  linarith only [x,e]

include law law' in
theorem parity_comparison :
    (∀ t : ℝ, 0 ≤ t → M₀(ρ,t) ≤ C*M₀(σ,t)) ↔
    (∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, parity(A,n,t) ≤ C*parity(B,n,t)) := by
  refine ⟨fun h t _ n => max_code _ _ _ _ _ _ ones_onto ρ law σ law'
    (compare_ge_one A ρ law B σ law' h) h,fun h t ht => ?_⟩
  have a := le_of_tendsto_of_tendsto' (cube_limit t A ρ law ht)
    ((cube_limit t B σ law' ht).const_mul C) (h t ht)
  have pos : 0 < unit₁ := mul_pos (mul_pos zero_lt_two (Real.log_pos (by norm_num))) binary_abs.2
  rw [mul_left_comm C] at a
  exact le_of_mul_le_mul_left a pos

include law law' in
theorem optimal_codes :
    (∀ t : ℝ, 0 ≤ t → M₀(ρ,t) ≤ C*M₀(σ,t)) ↔
    ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)), Function.Surjective p.mulVec →
      ∀ (d : ℕ+) (g : LocalPerm) (z : J → W),
        sw(A,p,d,g,z) ≤ C * sw(B,p,d,g,z) := by
  constructor
  · intro h I J _ _ p onto d g z
    exact max_code p d z g A B onto ρ law σ law' (compare_ge_one A ρ law B σ law' h) h
  exact fun h => (parity_comparison A ρ law B σ law').mpr
    (fun t _ n => h _ ones_onto 2 1 (cubeScores n t))

theorem parity_suffices :
    (∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, parity(A,n,t) ≤ C*parity(B,n,t)) ↔
    ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)), Function.Surjective p.mulVec →
      ∀ (d : ℕ+) (g : LocalPerm) (z : J → W),
        sw(A,p,d,g,z) ≤ C * sw(B,p,d,g,z) := by
  obtain ⟨ρ,_,_,a⟩ := Frame.frame_exists A
  obtain ⟨σ,_,_,b⟩ := Frame.frame_exists B
  exact (parity_comparison A ρ a B σ b).symm.trans (optimal_codes A ρ a B σ b)

end HeightGeometry.Cuts
