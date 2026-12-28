import TriangleGraphs
import NoScalar

/-!
# A single diagonal gain has unbounded scalar distortion

The matrix has three rows and four columns. Each column
has the same coefficients. The first three use the first
frame. The last uses the second frame.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix
namespace HeightGeometry.Tower
open Gaussian Discrete Discrete.PartitionProfile Branch MeasureTheory
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
local notation "T" => (Unit ⊕ Unit)
local notation "row(" O ")" => (Matrix.of fun (_ : Unit) (_ : T) => (1:O))

local notation "M" => (triangle (1 : Matrix Unit Unit (𝓞 F)))
local notation "ff(" f "," g ")" => (threeCopies (pairOf f g))
local notation "zz(" ξ ")" => (threeCopies (fun _ : T => (ξ,(0:ℝ))))
local notation "E(" A "," ξ "," f "," g ")" => (sweepGain A M ff(f,g) zz(ξ) 2 2)
local notation "T₁(" A "," ξ "," f "," g ")" => (totalGain A M ff(f,g) zz(ξ))

local notation "Mat(" n ")" => (Matrix (Fin n) (Fin n) (ZMod 2))

theorem no_triangle_bound (C : ℝ) (hc : 0 ≤ C) :
    ∃ (n : ℕ) (ξ : Site →₀ ℝ) (g : Mat(n) → LocalPerm),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (s : Mat(n) → Ω → ℝ),
        (∀ P Q, Integrable (fun ω => |s P ω - s Q ω|) ν) →
        ∀ a : ℝ, 0 < a → ¬ ∀ P Q,
          a * E(A,ξ,(g P),(g Q)) ≤ (∫ ω, |s P ω - s Q ω| ∂ν) ∧
          (∫ ω, |s P ω - s Q ω| ∂ν) ≤ C * a * E(A,ξ,(g P),(g Q)) := by
  simpa only [triangle_pair] using no_scalar_bound A 2 (by decide) C hc

end HeightGeometry.Tower
