import ScalarDistortion

/-!
# Distortion of the square root of rank distance

Use binary square matrices. The identity has full
rank. Each outer product has rank at most one.
-/

noncomputable section
open Matrix MeasureTheory
namespace HeightGeometry.CutMetric
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "K" => (ZMod 2)
local notation "G" => (Matrix I I K)
local notation "V" => (I → K)

theorem generate_identity (f : G → ℝ)
    (h : ∀ (u v : V) (x : G), f (x+vecMulVec u v) = f x) :
    ∀ x : G, f (x+1) = f x := by
  let e : I → V := fun i => Pi.single i 1
  have all : ∑ i : I, vecMulVec (e i) (e i) = (1:G) := by
    ext i j
    rw [Matrix.sum_apply]
    simp [e,vecMulVec_apply,Pi.single_apply,Matrix.one_apply]
  intro x
  rw [← all]
  suffices ∀ a : Finset I, f (x + ∑ i ∈ a, vecMulVec (e i) (e i)) = f x from this _
  intro a
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i b off ih =>
    rw [Finset.sum_insert off,add_comm (vecMulVec _ _),← add_assoc,h,ih]

omit [Fintype I] [DecidableEq I] in
theorem exponent_two (a : G) : a+a = 0 := by
  ext i j
  rw [Matrix.add_apply,Matrix.zero_apply,← two_mul]
  have eq : (2:K) = 0 := by decide
  rw [eq,zero_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (s : Matrix I I (ZMod 2) → Ω → ℝ)
  (i : ∀ x y, Integrable (fun ω => |s x ω - s y ω|) μ)
  {a b : ℝ}
  (lo : ∀ x y : Matrix I I (ZMod 2), a * Real.sqrt ((x-y).rank : ℝ) ≤ ∫ ω, |s x ω - s y ω| ∂μ)
  (hi : ∀ x y : Matrix I I (ZMod 2), (∫ ω, |s x ω - s y ω| ∂μ) ≤ b * Real.sqrt ((x-y).rank : ℝ))

include i lo hi in
theorem rank_distortion (pos : 0 ≤ b) :
    a * Real.sqrt (Fintype.card I) ≤ 4 * b := by
  apply score_bound (μ := μ) vecMulVec (1:G) Matrix.add_vecMulVec Matrix.vecMulVec_add
    generate_identity exponent_two s i
  · intro x
    simpa only [add_sub_cancel_left,Matrix.rank_one] using lo (x+1) x
  intro u v x
  apply (hi (x + vecMulVec u v) x).trans
  rw [add_sub_cancel_left]
  apply mul_le_of_le_one_right pos
  simpa using Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr (rank_vecMulVec_le u v))

end HeightGeometry.CutMetric
