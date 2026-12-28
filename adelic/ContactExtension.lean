import New.ModP.ParabolicBundle.HNFiltration.Basic

/-!
# Extending a Harder–Narasimhan filtration by full contact

Let h be the filtration of a marked bundle. Give new points
weights of total norm at most m times the norm of h. If the
new terms attain their joint upper bound at h, the enlarged
filtration is exactly the multiple (1 + m) of h.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {I J : Type} [Fintype I] [Fintype J] {ν : I ↪ OnePoint K}
  {μ : J ↪ OnePoint K} {ρ : I ⊕ J ↪ OnePoint K} {z : I → X} {y : J → X}
  {m : ℝ≥0}

local notation "h" => hnFiltration ν z

private theorem add_marks (union : ⇑ρ = Sum.elim ν μ) (ξ : LimitBundleFiltration X) :
    parabolicDegree ρ (Sum.elim z y) ξ =
      parabolicDegree ν z ξ + ∑ j, localParabolicDegree (μ j) (y j) ξ := by
  simp [parabolicDegree,union,sub_add_eq_add_sub]

/-- The new weights are tested on the original filtration only.
The conclusion holds for the whole enlarged filtration. -/
theorem extend_full_contact (union : ⇑ρ = Sum.elim ν μ)
    (size : ∑ j, ‖y j‖ ≤ m * ‖h‖)
    (full : m * ‖h‖^2 ≤ ∑ j, localParabolicDegree (μ j) (y j) h) :
    hnFiltration ρ (Sum.elim z y) = (1+m) • h := by
  let H := hnFiltration ρ (Sum.elim z y)
  have old := isGradientOn_hnFiltration ν z
  have ext := isGradientOn_hnFiltration ρ (Sum.elim z y)
  have bound : ‖H‖ ≤ ((1+m : ℝ≥0) : ℝ) * ‖h‖ := by
    rcases (CatZeroCone.norm_nonneg H).eq_or_lt with zero | pos
    · rw [← zero]
      exact mul_nonneg (1+m).coe_nonneg (CatZeroCone.norm_nonneg _)
    apply le_of_mul_le_mul_right _ pos
    have upper : ‖H‖^2 ≤ ⟪h,H⟫ + ∑ j, ‖y j‖ * ‖H‖ := by
      refine ext.norm_sq_le.trans ?_
      rw [add_marks union]
      exact add_le_add (old.le_inner H ext.mem)
        (Finset.sum_le_sum fun _ _ => localParabolicDegree_le_norm_mul_norm ..)
    rw [← Finset.sum_mul] at upper
    rw [NNReal.coe_add,NNReal.coe_one]
    nlinarith only [upper,inner_le_norm_mul_norm (h) H,
      mul_le_mul_of_nonneg_right size pos.le]
  have gain : ((1+m : ℝ≥0) : ℝ) * ‖h‖^2 ≤ ⟪H,h⟫ := by
    have test := ext.le_inner (h) old.mem
    rw [add_marks union] at test
    rw [NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
    exact (add_le_add old.norm_sq_le full).trans test
  apply eq_of_norm_le_of_sq_le_inner bound (CatZeroCone.norm_smul ..).le
  rw [CatZeroCone.inner_smul_right,mul_pow,pow_two (((1+m : ℝ≥0) : ℝ)),mul_assoc]
  exact mul_le_mul_of_nonneg_left gain (1+m).coe_nonneg

/-- The slack in the original variational inequality bounds all
the additional local terms in excess of the global pairing. -/
theorem full_contact_budget (off : ∀ i j, ν i ≠ μ j)
    (size : ∑ j, ‖y j‖ ≤ m * ‖h‖)
    (full : m * ‖h‖^2 ≤ ∑ j, localParabolicDegree (μ j) (y j) h)
    {ξ : LimitBundleFiltration X} (finite : ξ.HasFiniteDegree) :
    (∑ j, localParabolicDegree (μ j) (y j) ξ) - m * ⟪h,ξ⟫ ≤
      ⟪h,ξ⟫ - parabolicDegree ν z ξ := by
  let ρ : I ⊕ J ↪ OnePoint K := ⟨Sum.elim ν μ,ν.injective.sumElim μ.injective off⟩
  have test := (isGradientOn_hnFiltration ρ (Sum.elim z y)).le_inner ξ finite
  have union : ⇑ρ = Sum.elim ν μ := rfl
  rw [add_marks union,extend_full_contact union size full,CatZeroCone.inner_smul_left,
    NNReal.coe_add,NNReal.coe_one] at test
  linarith

end JetGeometry
