import TriangleWidth
import MeanScale

/-!
# The perimeter law and its equality case

Use the variance norm for the side lengths. The tensor
normalization gives at most half the perimeter for parity
at two. Equality for one nonconstant triangle determines
the Gaussian law in every common frame.
-/

noncomputable section
open NumberField MeasureTheory Gaussian Discrete Discrete.PartitionProfile
open scoped NNReal
namespace HeightGeometry.Tower
open Branch
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F) (d : ℕ+)
  (g : LocalPerm) (ρ : ProbabilityMeasure ℝ≥0) (law : FrameLaw A (Frame.rescaled ρ))
local notation "T" => (Unit ⊕ Unit)
local notation "V" => (Site →₀ ℝ)
local notation "W" => ((Site →₀ ℝ) × ℝ)
local notation "pair₀(" x "," y ")" => (pairOf ((x:V),(0:ℝ)) ((y:V),(0:ℝ)))
local notation "ratio" => (∫ v : ℝ≥0, Real.sqrt (v:ℝ) ∂ρ)
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))
local notation "row(" J ")" => (Matrix.of fun (_ : Unit) (_ : J) => (1:𝓞 F))
local notation "pair₁(" x "," y ")" =>
  (arithmeticSweep A row(T) d (fun _ => g) pair₀(x,y))
local notation "f₀(" x ")" => (frame g (x,(0:ℝ)))
variable (x y : V) (z : Fin 3 → V)
local notation "pts(" z ")" => (fun j : Fin 3 => (z j,(0:ℝ)))
local notation "edge(" z "," i "," j ")" => q((z i - z j))
local notation "per(" z ")" => (edge(z,0,1)+edge(z,1,2)+edge(z,2,0))
local notation "q₀" => (Real.sqrt (2*Real.pi))
local notation "three(" A "," z ")" =>
  (arithmeticSweep A row(Fin 3) d (fun _ => g) pts(z))

include law in
theorem parity_triangle_width :
    three(A,z) = Real.log d * ratio * (per(z)/q₀) := by
  have i (x y : V) := integrable_range A 2 pair₀(x,y) law (by decide)
  have e : 2 * three(A,z) = pair₁((z 0),(z 1)) + pair₁((z 1),(z 2)) + pair₁((z 2),(z 0)) := by
    rw [parity_sweep A d _ g law,parity_sweep A d _ g law,parity_sweep A d _ g law,
      parity_sweep A d _ g law,mul_left_comm,← integral_const_mul]
    simp_rw [triangle_range]
    erw [integral_add ((i (z 0) (z 1)).add (i (z 1) (z 2))) (i (z 2) (z 0))]
    simp only [Pi.add_apply,integral_add (i _ _) (i _ _)]
    ring
  rw [edge_width A d g ρ law,edge_width A d g ρ law,edge_width A d g ρ law] at e
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [e]
  ring

local notation "bits(" A "," z ")" =>
  (q₀/2 * (arithmeticSweep A row(Fin 3) 2 (fun _ => g) pts(z) / Real.log 2))

include law in
theorem parity_perimeter : bits(A,z) = ratio * (per(z)/2) := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hp : q₀ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [parity_triangle_width A 2 g ρ law]
  norm_num
  field_simp

theorem perimeter_rigidity (pos : 0 < per(z)) :
    0 < bits(A,z) ∧ bits(A,z) ≤ per(z)/2 ∧
      (bits(A,z) = per(z)/2 ↔ FrameLaw A SiteLaw.law) := by
  obtain ⟨ρ,_,_,h⟩ := Frame.frame_exists A
  obtain ⟨l,u,_,e⟩ := mean_scale A ρ h
  rw [parity_perimeter A g ρ h]
  have k : 0 < per(z)/2 := half_pos pos
  exact ⟨mul_pos l k,mul_le_of_le_one_left k.le u,
    (mul_eq_right₀ k.ne').trans e⟩

end HeightGeometry.Tower
