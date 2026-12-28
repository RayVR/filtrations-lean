import New.Model.Gaussian.Model.Rotation

/-!
# A quadratic estimate for unequal rotations

Cross terms from distinct copies vanish. The CAT(0)
inner product bounds the remaining terms from below.
The price of changing a rotation is at most the squared
Euclidean distance of its coefficient pairs times the
two norms.
-/

noncomputable section
open Discrete Discrete.PartitionProfile CatZeroCone
open scoped NNReal CatZeroCone RealInnerProductSpace
namespace HeightGeometry.Frame
variable {K : Type} [Field K] (G : GaussianModel K) (a b : UnitPair)
  (x y : PartitionProfile)
local notation "R(" a ")" => (Symmetry.rotation a)
local notation "u(" a "," i ")" => ((UnitPair.toFun a i : ℝ≥0) : ℝ)
local notation "cost(" a "," b ")" =>
  ((u(a,0) - u(b,0)) ^ 2 + (u(a,1) - u(b,1)) ^ 2)
local notation "f(" x ")" => (GaussianModel.filtration G x)

theorem rotated_sum : R(a) • f(x) =
    a 0 • Symmetry.copy 0 • f(x) ∔ a 1 • Symmetry.copy 1 • f(x) := by
  simpa only [one_smul,mul_one,SMulCommClass.smul_comm (Symmetry.copy 0) (a 0),
    SMulCommClass.smul_comm (Symmetry.copy 1) (a 1)] using!
    (G.isSelfSimilar_ray x).rotation_smul a 1

theorem rotation_pair :
    (u(a,0)*u(b,0) + u(a,1)*u(b,1)) * ⟪f(x), f(y)⟫ ≤ ⟪R(a) • f(x), R(b) • f(y)⟫ := by
  rw [rotated_sum G a x,rotated_sum G b y]
  refine le_trans ?_ (le_inner_coneAdd_coneAdd ..)
  have e : ⟪Symmetry.copy 1 • f(x), Symmetry.copy 0 • f(y)⟫ = 0 :=
    (CatZeroCone.inner_comm ..).trans (G.inner_copy_filtration y x)
  simp only [inner_smul_smul,inner_group_smul,G.inner_copy_filtration,e]
  exact le_of_eq (by ring)

theorem pair_cost :
    cost(a,b) = 2 - 2 * (u(a,0)*u(b,0) + u(a,1)*u(b,1)) := by
  have p (c : UnitPair) : u(c,0)^2 + u(c,1)^2 = 1 := by exact_mod_cast c.sq_add_sq
  linarith only [p a,p b]

theorem rotation_energy :
    dist f((R(a) • x)) f((R(b) • y)) ^ 2 ≤
      dist f(x) f(y) ^ 2 + cost(a,b) * ‖f(x)‖ * ‖f(y)‖ := by
  rw [← GaussianModel.symmetry_smul_filtration,← GaussianModel.symmetry_smul_filtration,
    dist_sq_eq,dist_sq_eq,norm_group_smul,norm_group_smul]
  have e := mul_le_mul_of_nonneg_left (inner_le_norm_mul_norm f(x) f(y))
    (show 0 ≤ cost(a,b) from add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [pair_cost] at e ⊢
  linarith only [e,rotation_pair G a b x y]

end HeightGeometry.Frame
