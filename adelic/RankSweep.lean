import GraphFrames
import AllPairs
import MeanScale

/-!
# The square root of matrix rank as a sweep cost

Fix the row [1,1] and the coefficient vector.
Vary only the two frames. The identity holds at every
modulus with the same frames. Graphs turn
each matrix over a finite field into one frame.
The reverse labels all agree.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix
namespace HeightGeometry.Tower
open Gaussian Discrete Discrete.PartitionProfile Branch MeasureTheory
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (d : ℕ+)
local notation "T" => (Unit ⊕ Unit)
local notation "row(" O ")" => (Matrix.of fun (_ : Unit) (_ : T) => (1:O))
open scoped NNReal
variable (ρ : ProbabilityMeasure ℝ≥0) (law : FrameLaw A (Frame.rescaled ρ))
local notation "ratio" => (∫ v : ℝ≥0, Real.sqrt (v:ℝ) ∂ρ)

def pairCost (ξ : Site →₀ ℝ) (f g : LocalPerm) :=
  arithmeticSweep A row(𝓞 F) d (pairOf f g) (fun _ => (ξ,0))

include law in
theorem graph_cost (k I : Type) [Field k] [Fintype k] [Fintype I] :
    ∃ (ξ : Site →₀ ℝ) (g : Matrix I I k → LocalPerm),
      ∀ P Q (d : ℕ+), pairCost A d ξ (g P) (g Q) =
        Real.log d * ratio * Real.sqrt (Real.log (Fintype.card k) / Real.pi) *
          Real.sqrt ((P-Q).rank : ℝ) := by
  classical
  obtain ⟨ξ,u,_,_,e⟩ := Flags.graph_frames (Pi.basisFun k I)
  let g (P : Matrix I I k) := u (Matrix.toLin' P)
  refine ⟨ξ,g,fun P Q d => ?_⟩
  obtain ⟨rev,f,x,y,a,b,_,w⟩ := e (Matrix.toLin' P) (Matrix.toLin' Q)
  let z := fun _ : T => (ξ,(0:ℝ))
  have fw : frames (pairOf (g P) (g Q)) z = pairOf (frame f (x,0)) (frame f (y,0)) := by
    funext j
    cases j
    · exact a
    exact b
  have bw : frames (pairOf (g P) (g Q)) (-z) =
      pairOf (frame (g P) (-ξ,0)) (frame (g P) (-ξ,0)) := by
    funext j
    cases j
    · simp [z,pairOf,frames]
    simpa [z,pairOf,frames,g] using rev.symm
  have r : Module.finrank k (LinearMap.range (Matrix.toLin' P - Matrix.toLin' Q)) =
      (P-Q).rank := by rw [← map_sub]; rfl
  rw [pairCost,two_frame_formula A d ρ law _ z fw bw,w,r,sub_self]
  have zero : siteVariance 0 = 0 := by simp [siteVariance]
  rw [zero,zero_div,Real.sqrt_zero,mul_zero,add_zero,
    show 2 * ((P-Q).rank:ℝ) * Real.log (Fintype.card k) / (2*Real.pi) =
      Real.log (Fintype.card k) / Real.pi * (P-Q).rank by ring,
    Real.sqrt_mul (by positivity)]
  ring

end HeightGeometry.Tower
