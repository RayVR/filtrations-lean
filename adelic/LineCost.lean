import LineReversal
import NormalHinge

/-!
# A row with coincident or opposite inputs
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Discrete Discrete.PartitionProfile
  Gaussian Gaussian.RankFamily ValuedModule RankModule Matrix Module
open scoped NNReal

namespace HeightGeometry.Branch
open Flags
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "T" => (Unit ⊕ Unit)
variable {K : Type} [Field K]
  {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => gaussianMeanSlope lim sym
local notation "A" => (Matrix.of (fun (_ : Unit) (_ : T) => (1:K)))

def pairOf {B : Type} (a b : B) : T → B := Sum.elim (fun _ => a) (fun _ => b)

theorem pair_value (g : LocalPerm) (ξ η : Site →₀ ℝ) :
    (W).vol A (pairOf (frame g (ξ,0)) (frame g (η,0))) =
      Real.sqrt (siteVariance (ξ-η)/(2*Real.pi)) := by
  have e := Edge.log_row g ξ η lim sym (fun i => i.rank) (fun _ _ => rfl) 0 0
  rw [Lines.normal_hinge] at e
  rw [show pairOf (frame g (ξ,0)) (frame g (η,0)) =
    frame g ∘ Edge.two (ξ,0) (η,0) from funext fun i => by cases i <;> rfl]
  exact e

theorem repeated (g : LocalPerm) (ξ : Site →₀ ℝ) :
    (W).vol A (pairOf (frame g (ξ,0)) (frame g (ξ,0))) = 0 := by
  rw [pair_value,sub_self]
  simp [siteVariance]

theorem opposite (g : LocalPerm) (ξ : Site →₀ ℝ) {b : ℝ}
    (h : siteVariance ξ = 2*b) :
    (W).vol A (pairOf (frame g (ξ,0)) (frame g (-ξ,0))) = 2 * Real.sqrt (b/Real.pi) := by
  rw [pair_value,sub_neg_eq_add,← two_smul ℝ ξ,siteVariance_smul,h]
  rw [show (2:ℝ)^2*(2*b)/(2*Real.pi) = 2^2*(b/Real.pi) by ring,
    Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]

end HeightGeometry.Branch
