import CutSupport

/-!
# Positive supporting lines and a uniform mesh

The opposite pair is even. Reflection in the two axes
allows a supporting line of nonnegative slope and intercept.
The slopes of consecutive chords then increase. Extending
each chord to zero still gives a nonnegative intercept.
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

theorem line_bounds {s t : ℝ} (hs : 0 ≤ s) (le : s ≤ t) :
    0 ≤ G s ∧ G s ≤ G t ∧ G t - G s ≤ (t-s)*G 1 := by
  obtain ⟨a,b,pa,pb,e,m⟩ := lines s hs
  obtain ⟨u,v,pu,pv,w,k⟩ := lines t (hs.trans le)
  have vb : v ≤ G 1 := by linarith only [pu,k 1 zero_le_one]
  refine ⟨e.symm ▸ add_nonneg pa (mul_nonneg hs pb),?_,?_⟩
  · rw [e]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right le pb) _).trans (m t (hs.trans le))
  exact le_trans (by linarith only [w,k s hs] : G t - G s ≤ (t-s)*v)
    (mul_le_mul_of_nonneg_left vb (sub_nonneg.mpr le))

include pos in
theorem chord_bounds (n : ℕ) :
    0 ≤ d(n) ∧ d(n) ≤ G 1 ∧ 0 ≤ c(n) ∧ d(n) ≤ d((n+1)) := by
  have x : 0 ≤ t(n) := by positivity
  have y : 0 ≤ t((n+1)) := by positivity
  have z : 0 ≤ t((n+1+1)) := by positivity
  have a : t((n+1)) = t(n)+h := by push_cast; ring
  have b : t((n+1+1)) = t((n+1))+h := by push_cast; ring
  obtain ⟨u,v,pu,pv,e,m⟩ := lines t((n+1)) y
  have h₁ : d(n) ≤ v := by
    rw [div_le_iff₀ pos]
    nlinarith only [e,m _ x,congrArg (· * v) a]
  have h₂ : v ≤ d((n+1)) := by
    rw [le_div_iff₀ pos]
    nlinarith only [e,m _ z,congrArg (· * v) b]
  have l : t(n) ≤ t((n+1)) := by rw [a]; linarith only [pos]
  refine ⟨div_nonneg (sub_nonneg.mpr (line_bounds lines x l).2.1) pos.le,
    h₁.trans (by linarith only [m 1 zero_le_one,pu]),sub_nonneg.mpr ?_,h₁.trans h₂⟩
  exact (mul_le_mul_of_nonneg_left h₁ x).trans (by linarith only [m _ x,pu])

include pos in
omit lines in
theorem chord_end (n : ℕ) :
    G t((n+1)) = c(n) + t((n+1))*d(n) := by
  rw [show t((n+1)) = t(n)+h by push_cast; ring]
  field_simp
  ring

end HeightGeometry.Cuts
