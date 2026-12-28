import AllPairs
import BinaryWidth

/-!
# Width of a triangle in a common frame

For any three real numbers, twice their range is the sum of
the three absolute differences. The identity also holds at ties.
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
theorem edge_width :
    pair₁(x,y) = Real.log d * ratio * (2*q((x-y))/q₀) := by
  have f : frames (fun _ => g) pair₀(x,y) = pairOf f₀(x) f₀(y) := by
    funext j
    cases j <;> rfl
  have b : frames (fun _ => g) (-pair₀(x,y)) = pairOf f₀((-x)) f₀((-y)) := by
    funext j
    cases j <;> simp [frames,pairOf]
  rw [two_frame_formula A d ρ law _ _ f b]
  have e : -x - -y = -(x-y) := by abel
  rw [e,siteVariance_neg,Real.sqrt_div siteVariance_nonneg]
  ring

theorem triple_span (a b c : ℝ) :
    2*(max (max a b) c - min (min a b) c) = |a-b|+|b-c|+|c-a| := by
  simp only [abs_eq_max_neg,max_def,min_def]
  split_ifs <;> linarith

theorem triangle_range (ω : Site → ℝ) :
    2 * scoreRange pts(z) ω = scoreRange pair₀((z 0),(z 1)) ω +
      scoreRange pair₀((z 1),(z 2)) ω + scoreRange pair₀((z 2),(z 0)) ω := by
  let f := fun j : Fin 3 => SiteLaw.score ω (z j,0)
  have hi : Finset.univ.sup' Finset.univ_nonempty f = max (max (f 0) (f 1)) (f 2) := by
    apply le_antisymm ((Finset.sup'_le_iff _ _).mpr ?_)
      (max_le (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
        (Finset.le_sup' f (Finset.mem_univ 2)))
    intro i _
    fin_cases i <;> simp [le_max_iff]
  have lo : Finset.univ.inf' Finset.univ_nonempty f = min (min (f 0) (f 1)) (f 2) := by
    apply le_antisymm
      (le_min (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1)))
        (Finset.inf'_le f (Finset.mem_univ 2))) ((Finset.le_inf'_iff _ _).mpr ?_)
    intro i _
    fin_cases i <;> simp [min_le_iff]
  rw [pair_range,pair_range,pair_range,scoreRange]
  exact (congrArg (fun a : ℝ => 2*a) (congrArg₂ (· - ·) hi lo)).trans
    (triple_span (f 0) (f 1) (f 2))

end HeightGeometry.Tower
