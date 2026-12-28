import ConeRectangle
import RotationEnergy

/-!
# The cone of finite sums of profiles

The parentheses of a sum matter. Nonnegative dilation
is available on profiles. Distinct copies have a
nonnegative pairing, by superadditivity. For two rays
that admit rotations the sum of both cross terms is
also nonpositive. Thus each vanishes.
-/

noncomputable section
open Discrete Discrete.PartitionProfile CatZeroCone
open scoped CatZeroCone RealInnerProductSpace NNReal
namespace HeightGeometry.Frame

variable {K : Type} [Field K] {G : GaussianModel K} {x y z w : G.M.Filtration}
local notation "C(" i "," x ")" => (Symmetry.copy i • x)
local notation "R(" a "," x ")" => (Symmetry.rotation a • x)
local notation "self(" x ")" =>
  (GaussianModel.IsSelfSimilar (G := G) (fun c : ℝ≥0 => c • x))
local notation "dot(" a "," i ")" => ((UnitPair.toFun a i : ℝ≥0) : ℝ)

inductive ProfileSum (G : GaussianModel K) : G.M.Filtration → Prop
  | atom (p : PartitionProfile) : ProfileSum G (G.filtration p)
  | join {x y : G.M.Filtration} : ProfileSum G x → ProfileSum G y → ProfileSum G (x ∔ y)

namespace ProfileSum

theorem zero (G : GaussianModel K) : ProfileSum G 0 :=
  G.filtration_zero ▸ atom (G := G) 0

theorem scale (u : ProfileSum G x) (c : ℝ≥0) : ProfileSum G (c • x) := by
  induction u with
  | atom p => rw [← G.filtration_nnreal_smul]; exact atom _
  | join _ _ i j => rw [smul_coneAdd]; exact join i j

theorem image (u : ProfileSum G x) (σ : Symmetry) : ProfileSum G (σ • x) := by
  induction u with
  | atom p => rw [GaussianModel.symmetry_smul_filtration]; exact atom _
  | join _ _ i j => rw [group_smul_coneAdd]; exact join i j

theorem lower (u : ProfileSum G x) (v : ProfileSum G y) :
    0 ≤ ⟪C(0,x),C(1,y)⟫ := by
  induction u with
  | atom p =>
    induction v with
    | atom q => exact (G.inner_copy_filtration p q).ge
    | join _ _ i j =>
      rw [group_smul_coneAdd]
      exact (add_nonneg i j).trans (inner_add_inner_le ..)
  | join _ _ i j =>
    rw [group_smul_coneAdd,CatZeroCone.inner_comm]
    refine le_trans ?_ (inner_add_inner_le ..)
    rw [CatZeroCone.inner_comm C(1,y),CatZeroCone.inner_comm C(1,y)]
    exact add_nonneg i j

theorem cancel (u : ProfileSum G x) (v : ProfileSum G y) (a : self(x)) (b : self(y)) :
    ⟪C(0,x),C(1,y)⟫ = 0 := by
  have s := a.inner_copy_add_inner_copy_nonpos b
    (by simp [CatZeroCone.inner_smul_left, CatZeroCone.inner_smul_right, sq, mul_assoc])
  simp only [one_smul] at s
  exact le_antisymm (by linarith only [s,lower v u]) (lower u v)

theorem rotate_pair (u : ProfileSum G x) (v : ProfileSum G y) (a : self(x)) (b : self(y))
    (c : UnitPair) (r : ℝ≥0) :
    R(c,(r • (x ∔ y))) = C(0,((c 0 * r) • (x ∔ y))) ∔ C(1,((c 1 * r) • (x ∔ y))) := by
  simp only [smul_coneAdd,group_smul_coneAdd,a.rotation_smul c r,b.rotation_smul c r]
  apply (rectangle_pair ?_).1
  rw [← a.rotation_smul c r,← b.rotation_smul c r,inner_group_smul]
  have zero := cancel u v a b
  have rev : ⟪C(1,x),C(0,y)⟫ = 0 := (CatZeroCone.inner_comm ..).trans (cancel v u b a)
  simp only [SMulCommClass.smul_comm (Symmetry.copy _) (_ : ℝ≥0),inner_smul_smul,
    inner_group_smul,zero,rev,NNReal.coe_mul]
  have h : dot(c,0)^2 + dot(c,1)^2 = 1 := by exact_mod_cast c.sq_add_sq
  linear_combination -(r:ℝ)^2 * ⟪x,y⟫ * h

theorem stable (u : ProfileSum G x) : self(x) := by
  induction u with
  | atom p => exact G.isSelfSimilar_ray p
  | join v w a b =>
    exact ⟨rotate_pair v w a b,by simp [CatZeroCone.norm_smul,mul_pow]⟩

theorem orthogonal (u : ProfileSum G x) (v : ProfileSum G y) :
    ⟪C(0,x),C(1,y)⟫ = 0 := cancel u v u.stable v.stable

end ProfileSum
end HeightGeometry.Frame
