import TriangleGain
import TotalGain

/-!
# When the triangle attains its total gain at two

Suppose the initial sweep is proportional to the logarithm
of the modulus. In the triangle, every even modulus gives
the same diagonal gain. The value is maximal.
-/

noncomputable section
open NumberField Matrix Gaussian Discrete
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (p : Matrix I J (𝓞 F)) (f : J ⊕ I → LocalPerm) (u : J ⊕ I → (Site →₀ ℝ) × ℝ)
local notation "E(" c ")" => (sweepGain A (triangle p) (threeCopies f) (threeCopies u) c c)
local notation "S(" c ")" => (arithmeticSweep A (p.fromCols 1) c f u)
variable {r : ℝ} (h : ∀ k : ℕ+, arithmeticSweep A (p.fromCols 1) k f u = Real.log k * r)
include h

theorem triangle_even (k : ℕ+) : E(k*2) = S(2) := by
  rw [triangle_gain,sweepGain,show k*2*(k*2) = k*2*k*2 by rw [mul_assoc (k*2)]]
  have e : (((2:ℕ+) : 𝓞 F)) = 2 := by norm_num
  rw [← e,border_sweep,border_sweep,h,h,h,log_mul,log_mul]
  ring

theorem triangle_maximum :
    totalGain A (triangle p) (threeCopies f) (threeCopies u) = ENNReal.ofReal S(2) := by
  unfold totalGain
  refine le_antisymm (iSup_le fun k => ENNReal.ofReal_le_ofReal ?_)
    (le_iSup_of_le 2 (by rw [triangle_at_two]))
  exact (diagonal_grows A _ _ _ (triangle_onto p) k 2).trans_eq (triangle_even A p f u h k)

end HeightGeometry.Tower
