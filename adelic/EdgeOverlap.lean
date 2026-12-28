import EdgeSegment

/-!
# The overlap of two labels

The sum of the two entry values minus their pair rank
is nonnegative. Its triangle inequality is an equality
at every point of the segment between the labels.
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


/-- The overlap obtained from the rank of a row of ones. -/
def overlap (x y : V) : ℝ := laplace x+laplace y-joinC N g x y

theorem overlap_swap (x y : V) : overlap N g x y = overlap N g y x := by
  rw [overlap,overlap,joinC,joinC,cols_swap,add_comm]

theorem overlap_bounds (x y : V) : 0 ≤ overlap N g x y ∧ overlap N g x y ≤ laplace y := by
  have eq : overlap N g x y = laplace y-rise N g x y := by unfold overlap rise; ring
  rw [eq]
  exact ⟨sub_nonneg.mpr (rise_upper N g _ _),sub_le_self _ (rise_nn N g _ _)⟩

theorem overlap_le (x y : V) : overlap N g x y ≤ laplace x :=
  (overlap_swap N g x y).le.trans (overlap_bounds N g y x).2

theorem overlap_chain (x y z : V) :
    overlap N g x y+overlap N g y z-laplace y ≤ overlap N g x z := by
  unfold overlap
  linarith only [C_triangle N g x y z]

theorem overlap_segment (x y : V) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    overlap N g x y =
      overlap N g x (along x y t)+overlap N g (along x y t) y-laplace (along x y t) := by
  have h := segment_eq N g x y ht
  unfold rise at h
  unfold overlap
  linarith only [h]

theorem deficit (x y : V) : laplace x-overlap N g x y ≤ laplace (x+(x-y)) := by
  have mid : along (x+(x-y)) y (1/2) = x := by unfold along; module
  have h := overlap_segment N g (x+(x-y)) y (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  rw [mid] at h
  linarith only [h,(overlap_bounds N g (x+(x-y)) y).1,overlap_le N g (x+(x-y)) x]

theorem same_coeff (ξ : Site →₀ ℝ) {a b : ℝ} (le : a ≤ b) :
    overlap N g (ξ,a) (ξ,b) = laplace (ξ,a) := by
  have upper : joinC N g (ξ,a) (ξ,b) ≤ laplace (ξ,b) := by
    have h : cols N g 0 (ξ,a) (ξ,b) ≤ single N g 0 (ξ,b) := by
      refine N.rankAllOnes_mono (by simp) ?_
      rintro (i|i)
      · exact ⟨i,⟨rfl,le⟩⟩
      exact ⟨i,le_rfl⟩
    rw [entry,zero_add] at h
    exact h
  refine (overlap_le N g _ _).antisymm ?_
  unfold overlap
  linarith only [upper]

theorem overlap_change (x : V) (η : Site →₀ ℝ) (s t : ℝ) :
    |overlap N g x (η,s)-overlap N g x (η,t)| ≤ |laplace (η,s)-laplace (η,t)| := by
  have go (u v : ℝ) (le : u ≤ v) : |overlap N g x (η,u)-overlap N g x (η,v)| ≤
      |laplace (η,u)-laplace (η,v)| := by
    have a := overlap_chain N g x (η,u) (η,v)
    have b := overlap_chain N g x (η,v) (η,u)
    rw [same_coeff N g _ le] at a
    rw [overlap_swap N g (η,v) (η,u),same_coeff N g _ le] at b
    rw [abs_of_nonpos (by linarith only [a])]
    linarith only [b,neg_le_abs (laplace (η,u)-laplace (η,v))]
  rcases le_total s t with h|h
  · exact go s t h
  rw [abs_sub_comm,abs_sub_comm (laplace _)]
  exact go t s h

end HeightGeometry.Edge
