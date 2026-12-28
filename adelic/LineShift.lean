import OverlapLines

/-!
# Change of the integral when a line moves

A translation of the parameter fixes the first label.
The triangle inequality at the old and new intermediate
labels gives two bounds. Each bound integrates exactly.
-/

noncomputable section
open Matrix Discrete Discrete.PartitionProfile Real Set Filter Topology
open scoped NNReal

namespace HeightGeometry.Edge

variable {O : Type} [CommRing O] (N : Gaussian.GaussianRank O)
open Gaussian

variable (g : LocalPerm)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "J" => (Unit ⊕ Unit)

open MeasureTheory Lines
variable (ξ η : Site →₀ ℝ) {a b : ℝ}


theorem section_exact (ha : 0 < a) (hb : 0 < b) (sum : a+b=1) (s r : ℝ) :
    let z := (a • ξ+b • η,s)
    sectionValue N g ξ η a b s r =
      overlap N g (ξ,s-b*r) z+overlap N g z (η,s+a*r)-laplace z := by
  have e : along (ξ,s-b*r) (η,s+a*r) b = (a • ξ+b • η,s) := by
    rw [along,show 1-b = a by linarith only [sum]]
    apply Prod.ext
    · rfl
    change a*(s-b*r)+b*(s+a*r) = s
    linarith only [congrArg (· * s) sum]
  exact e ▸ overlap_segment N g (ξ,s-b*r) (η,s+a*r)
    (show b ∈ Icc 0 1 from ⟨hb.le,by linarith only [ha,sum]⟩)

theorem line_increments (ha : 0 < a) (hb : 0 < b) (sum : a+b=1)
    (s t : ℝ) (lt : s < t) :
    let L (u : ℝ) := ∫ r, sectionValue N g ξ η a b u r
    let m := a • ξ+b • η
    (t-s)*(laplace (m,s)/(a*b)) ≤ L t-L s ∧ L t-L s ≤ (t-s)*(laplace (m,t)/(a*b)) := by
  intro L m
  let c := (t-s)/b
  let d := (t-s)/(a*b)
  let X (r) := (ξ,s-b*r)
  let Y (r) := (η,s+a*r)
  let q (u r : ℝ) := overlap N g (m,u) (Y r)
  let f := sectionValue N g ξ η a b
  have moveX (r : ℝ) : (ξ,t-b*(r+c)) = X r := by
    unfold X c
    rw [mul_add,mul_div_cancel₀ _ hb.ne']
    congr 1
    ring
  have moveY (r : ℝ) : (η,t+a*(r+c)) = Y (r+d) := by
    unfold Y c d
    congr 1
    field_simp
    linarith only [congrArg (· * (t-s)) sum]
  have nn : 0 ≤ d := div_nonneg (sub_nonneg.mpr lt.le) (mul_pos ha hb).le
  have read (u : ℝ) : Integrable (fun r => q u (r+d)-q u r) ∧
      (∫ r, q u (r+d)-q u r) = (t-s)*(laplace (m,u)/(a*b)) := by
    have j := jump (fixed_int N g η (m,u) ha s) nn
    refine ⟨j.1,j.2.trans ?_⟩
    ring
  have int : Integrable (fun r => f t (r+c)-f s r) :=
    ((section_int N g ξ η ha hb t).comp_add_right c).sub (section_int N g ξ η ha hb s)
  have val : (∫ r, f t (r+c)-f s r) = L t-L s := by
    have i : Integrable (f t) := section_int N g ξ η ha hb t
    rw [integral_sub (i.comp_add_right c) (section_int N g ξ η ha hb s),
      integral_add_right_eq_self (f t) c]
  rw [← val,← (read s).2,← (read t).2]
  constructor
  · refine integral_mono (read s).1 int (fun r => ?_)
    change q s (r+d)-q s r ≤ overlap N g (ξ,t-b*(r+c)) (η,t+a*(r+c)) - f s r
    rw [moveX,moveY]
    have eq : f s r = overlap N g (X r) (m,s) + q s r - laplace (m,s) :=
      section_exact N g ξ η ha hb sum s r
    rw [eq]
    unfold q
    linarith only [overlap_chain N g (X r) (m,s) (Y (r+d))]
  refine integral_mono int (read t).1 (fun r => ?_)
  have eq : f t (r+c) = overlap N g (ξ,t-b*(r+c)) (m,t) +
      overlap N g (m,t) (η,t+a*(r+c)) - laplace (m,t) :=
    section_exact N g ξ η ha hb sum t (r+c)
  rw [moveX,moveY] at eq
  change f t (r+c)-overlap N g (X r) (Y r) ≤ q t (r+d)-q t r
  rw [eq]
  unfold q
  linarith only [overlap_chain N g (X r) (m,t) (Y r)]

end HeightGeometry.Edge
