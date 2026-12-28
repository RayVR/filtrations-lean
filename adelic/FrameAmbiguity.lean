import LineCost
import AreaGeometry

/-!
# The forward labels need not determine the symmetric cost

Two copies of the same forward column admit different
reversals. Their integrated shared dimension can vanish
or increase without bound as the alphabet grows.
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

open Windows
def swept (J : GaussianLogVolume K) (g : T → LocalPerm) (x : T → V) :=
  ∫ t, dim (shared J A (frames g x) (frames g (-x)) t)

theorem row_onto : Function.Surjective (A).mulVec := by
  have h : (1 : Matrix Unit Unit K).bordered = A := by
    ext i j
    cases j <;> simp [Matrix.bordered]
  rw [← h]
  exact Matrix.bordered_mulVec_surjective _

theorem reversal_cost (k : Type) [Field k] [Fintype k] :
    ∃ (g h : T → LocalPerm) (x : T → V),
      frames g x = frames h x ∧ swept (W) g x = 0 ∧
      swept (W) h x = 2 * Real.sqrt (Real.log (Fintype.card k) / Real.pi) ∧
      0 < swept (W) h x := by
  obtain ⟨u,ξ,n,pairs⟩ := line_labels k
  obtain ⟨a,a₀,a₁⟩ := pairs none (some 0) (by simp)
  obtain ⟨b,b₀,b₁⟩ := pairs none (some 1) (by simp)
  obtain ⟨c,c₀,c₁⟩ := pairs (some 0) (some 1) (by simp)
  let x := pairOf (ξ,(0:ℝ)) (ξ,(0:ℝ))
  let g := pairOf a a
  let h := pairOf a b
  have e : frames g x = pairOf (u none) (u none) := by
    funext i
    cases i <;> exact a₀
  have f : frames h x = pairOf (u none) (u none) := by
    funext i
    cases i
    · exact a₀
    exact b₀
  have r : frames g (-x) = pairOf (u (some 0)) (u (some 0)) := by
    funext i
    cases i <;> simpa [g,x,frames,pairOf] using a₁
  have s : frames h (-x) = pairOf (u (some 0)) (u (some 1)) := by
    funext i
    cases i
    · simpa [h,x,frames,pairOf] using a₁
    simpa [h,x,frames,pairOf] using b₁
  have y : swept (W) g x = 0 := by
    unfold swept
    rw [(opposite_integral A (W) row_onto g x).2,e,r,← a₀,← a₁,repeated,repeated,add_zero]
  have z : swept (W) h x = 2 * Real.sqrt (Real.log (Fintype.card k) / Real.pi) := by
    unfold swept
    rw [(opposite_integral A (W) row_onto h x).2,f,s,← a₀,← c₀,← c₁,repeated,zero_add]
    exact opposite lim sym c ξ n
  refine ⟨g,h,x,e.trans f.symm,y,z,?_⟩
  rw [z]
  have pos : 0 < Real.log (Fintype.card k) :=
    Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  positivity

end HeightGeometry.Branch
