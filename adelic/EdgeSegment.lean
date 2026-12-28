import EdgeMidpoint

/-!
# Exact subdivision at every interior point

A split error cannot decrease when the interval is replaced
by the half that contains the split point. Convexity bounds
the error by a constant times the length of that half.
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


/-- Parametrize a line by its values at zero and one. -/
def along (x y : V) (t : ℝ) : V := (1-t) • x+t • y

theorem short_rise (x y : V) {a b : ℝ} (le : a ≤ b) (hi : b ≤ 1) :
    rise N g (along x y a) (along x y b) ≤ (b-a)*laplace (along x y 2) := by
  let t := (b-a)/(2-a)
  have den : 0 < 2-a := by linarith only [le,hi]
  have prod : t*(2-a) = b-a := div_mul_cancel₀ _ den.ne'
  have nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr le) den.le
  have bound : t ≤ 1 := (div_le_one den).mpr (by linarith only [hi])
  have cb : t ≤ b-a := by nlinarith only [nn,prod,le,hi]
  have eq : (1-t) • along x y a + t • along x y 2 = along x y b := by
    have eq' : b = (1-t)*a+t*2 := by linarith only [prod]
    conv_rhs => rw [eq']
    unfold along
    module
  have h := rise_convex N g (along x y a) (along x y a) (along x y 2)
    (sub_nonneg.mpr bound) nn (sub_add_cancel 1 t)
  have z : rise N g (along x y a) (along x y a) = 0 := by
    rw [rise,joinC,cols_same,zero_add,sub_self]
  rw [eq,z,mul_zero,zero_add] at h
  exact h.trans (mul_le_mul cb (rise_upper N g _ _) (rise_nn N g _ _) (sub_nonneg.mpr le))

theorem bisect (x y : V) (a b : ℝ) :
    rise N g (along x y a) (along x y b) =
      rise N g (along x y a) (along x y ((a+b)/2)) +
      rise N g (along x y ((a+b)/2)) (along x y b) := by
  let d := along x y ((a+b)/2)-along x y a
  have w := rise_midpoint N g (along x y a) d
  rw [show d+along x y a = along x y ((a+b)/2) from sub_add_cancel _ _,
    show d+along x y ((a+b)/2) = along x y b by unfold d along; module] at w
  exact w

theorem segment_eq (x y : V) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    rise N g x y = rise N g x (along x y t) + rise N g (along x y t) y := by
  let d (a b : ℝ) := rise N g (along x y a) (along x y b)
  have tri (a b c) : d a c ≤ d a b + d b c := rise_triangle N g _ _ _
  let err (a b : ℝ) := d a t + d t b - d a b
  have split (n : ℕ) : ∃ a b : ℝ, a ≤ t ∧ t ≤ b ∧ b ≤ 1 ∧
      b-a = (1/2:ℝ)^n ∧ err 0 1 ≤ err a b := by
    induction n with
    | zero => exact ⟨0,1,ht.1,ht.2,le_rfl,by norm_num,le_rfl⟩
    | succ n ih =>
      obtain ⟨a,b,h₁,h₂,h₃,len,le⟩ := ih
      let m := (a+b)/2
      have mid : d a b = d a m + d m b := bisect N g x y a b
      rw [pow_succ,← len]
      rcases le_total t m with l|l
      · refine ⟨a,m,h₁,l,by unfold m; linarith,by unfold m; ring,le.trans ?_⟩
        unfold err
        linarith only [mid,tri t m b]
      refine ⟨m,b,l,h₂,h₃,by unfold m; ring,le.trans ?_⟩
      unfold err
      linarith only [mid,tri a m t]
  have bound (n : ℕ) : err 0 1 ≤ (1/2:ℝ)^n * laplace (along x y 2) := by
    obtain ⟨a,b,h₁,h₂,h₃,len,le⟩ := split n
    rw [← len]
    refine le.trans ?_
    unfold err d
    linarith only [short_rise N g x y h₁ ht.2,short_rise N g x y h₂ h₃,
      rise_nn N g (along x y a) (along x y b)]
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (laplace (along x y 2))
  rw [zero_mul] at lim
  have le := ge_of_tendsto lim (Eventually.of_forall bound)
  have lo := tri 0 t 1
  have eq : d 0 1 = d 0 t + d t 1 := lo.antisymm (sub_nonpos.mp le)
  simpa [d,along] using eq

end HeightGeometry.Edge
