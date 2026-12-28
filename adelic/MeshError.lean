import MaxPolygon

/-!
# A mesh estimate with a quadratic weight

On the mesh, monotonicity confines the error to one increment.
After the last interval, both slopes lie between zero and the
value at one. A single quadratic bound covers both cases.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal
namespace HeightGeometry.Cuts
variable {G : ℝ → ℝ}
  (lines : ∀ t, 0 ≤ t → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ G t = a + t*b ∧
    ∀ s, 0 ≤ s → a + s*b ≤ G s)
  {h : ℝ} (pos : 0 < h)
local notation "t(" n ")" => (((n:ℕ):ℝ)*h)
local notation "d(" n ")" => ((G t((n+1)) - G t(n))/h)
local notation "c(" n ")" => (G t(n) - t(n)*d(n))
include lines

include pos in
theorem mesh_error {n : ℕ} (wide : 1 ≤ h*t(n))
    {f : ℝ → ℝ} (mono : Monotone f)
    (grid : ∀ k : ℕ, k ≤ n → c(n) + f t(k) = G t(k))
    (last : ∀ s : ℝ, t(n) ≤ s → f s = s*d(n))
    {u : ℝ} (hu : 0 ≤ u) : |c(n) + f u - G u| ≤ h*(1+u^2)*G 1 := by
  have p := (line_bounds lines zero_le_one (le_refl (1:ℝ))).1
  apply abs_le.mpr
  rcases lt_or_ge u t(n) with lt|le
  · let k := ⌊u/h⌋₊
    have l : t(k) ≤ u := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg hu pos.le))
    have r : u ≤ t((k+1)) := by
      rw [Nat.cast_add,Nat.cast_one]
      exact ((div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)).le
    have kn : k < n := Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ pos).mp (l.trans_lt lt))
    have lo := le_trans (grid k kn.le).symm.le (add_le_add_right (mono l) c(n))
    have hi := le_trans (add_le_add_right (mono r) c(n)) (grid (k+1) kn).le
    have a := line_bounds lines (show 0 ≤ t(k) by positivity) l
    have b := line_bounds lines hu r
    have e : t((k+1)) = t(k)+h := by push_cast; ring
    have d1 : G t((k+1)) - G t(k) ≤ h*G 1 := by
      have e₁ := (line_bounds lines (show 0 ≤ t(k) by positivity) (l.trans r)).2.2
      rw [show t((k+1))-t(k) = h by linarith only [e]] at e₁
      exact e₁
    have upper : h*G 1 ≤ h*(1+u^2)*G 1 := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right pos.le
        (le_add_of_nonneg_right (sq_nonneg _))) p
    constructor <;> linarith only [lo,hi,a.2.1,b.2.1,d1,upper]
  have nonneg : 0 ≤ t(n) := by positivity
  have a := line_bounds lines nonneg le
  have b := chord_bounds lines pos n
  have bound : u - t(n) ≤ h*(1+u^2) := by
    have l := wide.trans (mul_le_mul_of_nonneg_left le pos.le)
    nlinarith only [mul_le_mul_of_nonneg_right l hu,pos,nonneg]
  have low := le_trans (grid n le_rfl).symm.le (add_le_add_right (mono le) c(n))
  rw [last u le] at low ⊢
  have high := mul_le_mul_of_nonneg_left b.2.1 (sub_nonneg.mpr le)
  have w := mul_le_mul_of_nonneg_right bound p
  constructor <;> linarith only [low,high,w,a.2.1,a.2.2]

end HeightGeometry.Cuts
