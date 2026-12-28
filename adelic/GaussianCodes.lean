import OptimalCodes

/-!
# Exact constants for comparison with the Gaussian model

The mean scale gives the lower constant. The expected maximum
of that scale and one gives the upper constant.
-/

noncomputable section
open NumberField MeasureTheory ProbabilityTheory Discrete Gaussian Filter Topology
open scoped NNReal
namespace HeightGeometry.Cuts
open Tower
local notation "W" => ((Site →₀ ℝ) × ℝ)
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (ρ : ProbabilityMeasure ℝ≥0) (law : FrameLaw A (Frame.rescaled ρ))
  (B : AdelicModel F) (base : FrameLaw B SiteLaw.law) {C : ℝ}
local notation "s(" v ")" => (Real.sqrt ((v:ℝ≥0):ℝ))
local notation "r" => (∫ v : ℝ≥0, s(v) ∂ρ)
local notation "e₀" => (∫ v : ℝ≥0, max 1 s(v) ∂ρ)
local notation "sw(" A "," p "," d "," g "," z ")" =>
  (arithmeticSweep A p d (fun _ => g) z)

theorem sweep_nonneg {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F))
    (d : ℕ+) (g : J → LocalPerm) (z : J → W) :
    0 ≤ arithmeticSweep A p d g z :=
  integral_nonneg fun _ => (cut_bounds A p p d _ _).1

include law base

theorem gaussian_upper :
    (∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)), Function.Surjective p.mulVec →
      ∀ (d : ℕ+) (g : LocalPerm) (z : J → W),
        sw(A,p,d,g,z) ≤ C * sw(B,p,d,g,z)) ↔ e₀ ≤ C := by
  let δ : ProbabilityMeasure ℝ≥0 := ⟨Measure.dirac 1, inferInstance⟩
  have h : FrameLaw B (Frame.rescaled δ) := by rwa [Frame.rescaled_normal δ rfl]
  constructor
  · intro f
    have x := (optimal_codes A ρ law B δ h).mpr f 1 zero_le_one
    simpa [δ] using x
  intro le I J _ _ p onto d g z
  exact (compare_codes p d z g A B onto ρ law base).2.trans
    (mul_le_mul_of_nonneg_right le (sweep_nonneg B p d _ z))

theorem gaussian_lower :
    (∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)), Function.Surjective p.mulVec →
      ∀ (d : ℕ+) (g : LocalPerm) (z : J → W),
        sw(B,p,d,g,z) ≤ C * sw(A,p,d,g,z)) ↔ 1 ≤ C*r := by
  let δ : ProbabilityMeasure ℝ≥0 := ⟨Measure.dirac 1, inferInstance⟩
  have h : FrameLaw B (Frame.rescaled δ) := by rwa [Frame.rescaled_normal δ rfl]
  constructor
  · intro f
    have x := (optimal_codes B δ h A ρ law).mpr f 0 le_rfl
    simpa [δ,max_eq_right (Real.sqrt_nonneg _)] using x
  intro le I J _ _ p onto d g z
  have c : 0 < C := pos_of_mul_pos_left (zero_lt_one.trans_le le) (mean_scale A ρ law).1.le
  apply le_trans (le_mul_of_one_le_left (sweep_nonneg B p d _ z) le)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (compare_codes p d z g A B onto ρ law base).1 c.le

theorem gaussian_stability {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F))
    (onto : Function.Surjective p.mulVec) (d : ℕ+) (g : LocalPerm) (z : J → W) :
    r * sw(B,p,d,g,z) ≤ sw(A,p,d,g,z) ∧
    sw(A,p,d,g,z) ≤ (1+r+Real.sqrt (2*(1-r)))/2 * sw(B,p,d,g,z) ∧
    sw(A,p,d,g,z) ≤ 5/4 * sw(B,p,d,g,z) := by
  obtain ⟨σ,i,m,h⟩ := Frame.frame_exists A
  obtain rfl := Frame.variance_unique A law h
  obtain ⟨e,l⟩ := upper_scale ρ i m
  exact ⟨(compare_codes p d z g A B onto ρ law base).1,
    (gaussian_upper A ρ law B base).mpr e p onto d g z,
    (gaussian_upper A ρ law B base).mpr (e.trans l) p onto d g z⟩

end HeightGeometry.Cuts
