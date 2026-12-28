import TriangleMaximum
import RankSweep

/-!
# The matrix rank metric from one fixed binary system

The diagonal gain at two is already the total gain.
In this system only the frames vary within each family.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix
namespace HeightGeometry.Tower
open Gaussian Discrete Discrete.PartitionProfile Branch MeasureTheory
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
local notation "T" => (Unit ⊕ Unit)
local notation "row(" O ")" => (Matrix.of fun (_ : Unit) (_ : T) => (1:O))
open scoped NNReal
variable (ρ : ProbabilityMeasure ℝ≥0) (law : FrameLaw A (Frame.rescaled ρ))
local notation "ratio" => (∫ v : ℝ≥0, Real.sqrt (v:ℝ) ∂ρ)
local notation "M" => (triangle (1 : Matrix Unit Unit (𝓞 F)))
local notation "ff(" f "," g ")" => (threeCopies (pairOf f g))
local notation "zz(" ξ ")" => (threeCopies (fun _ : T => (ξ,(0:ℝ))))
local notation "E(" A "," ξ "," f "," g ")" => (sweepGain A M ff(f,g) zz(ξ) 2 2)
local notation "T₁(" A "," ξ "," f "," g ")" => (totalGain A M ff(f,g) zz(ξ))

theorem unit_row {O : Type} [CommRing O] :
    (1 : Matrix Unit Unit O).fromCols 1 = row(O) := by
  ext i j
  cases j <;> simp

theorem triangle_pair (ξ : Site →₀ ℝ) (f g : LocalPerm) :
    E(A,ξ,f,g) = pairCost A 2 ξ f g := by
  rw [triangle_at_two,unit_row,pairCost]

include law in
theorem triangle_graphs (k I : Type) [Field k] [Fintype k] [Fintype I] :
    ∃ (ξ : Site →₀ ℝ) (g : Matrix I I k → LocalPerm), ∀ P Q,
      E(A,ξ,(g P),(g Q)) =
        Real.log 2 * ratio * Real.sqrt (Real.log (Fintype.card k) / Real.pi) *
          Real.sqrt ((P-Q).rank : ℝ) ∧
      T₁(A,ξ,(g P),(g Q)) = ENNReal.ofReal E(A,ξ,(g P),(g Q)) := by
  obtain ⟨ξ,g,e⟩ := graph_cost A ρ law k I
  refine ⟨ξ,g,fun P Q => ⟨?_,?_⟩⟩
  · rw [triangle_pair,e]
    norm_num
  let r := ratio * Real.sqrt (Real.log (Fintype.card k) / Real.pi) * Real.sqrt ((P-Q).rank : ℝ)
  rw [triangle_at_two]
  apply triangle_maximum (r := r)
  intro d
  rw [unit_row]
  exact (e P Q d).trans (by unfold r; ring)

end HeightGeometry.Tower
