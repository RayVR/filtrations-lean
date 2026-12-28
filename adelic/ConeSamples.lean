import ContactSupport

/-!
# Approximating the sum of two rays

Use the fibres of the cone sum itself. Test their mean against
each summand. Superadditivity combines the two lower bounds.
No formula for the fibres of the sum is required.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {I : Type} [Fintype I] [Nonempty I]
  {h k : LimitBundleFiltration X} {r u : ℝ≥0}

/-- The normalized mean is close to the cone sum. A small scale
controls the first term and large total mass controls the second. -/
theorem cone_sample_bound (μ : I ↪ OnePoint K) (left : h.HasFiniteDegree)
    (right : k.HasFiniteDegree)
    (hit : ∀ i, r * ‖h‖^2 ≤ localParabolicDegree (μ i) (r • h.fibre (μ i)) h)
    (hit' : ∀ i, r * ‖k‖^2 ≤ localParabolicDegree (μ i) (r • k.fibre (μ i)) k)
    (c d : ℝ≥0) (pos : 0 < r*u) :
    let a := c • h ∔ d • k
    let m := (Fintype.card I : ℝ≥0) * (r*u)
    let H := meanHNFiltration (fun i => a.fibre (μ i)) μ (r*u)
    (m : ℝ) * (dist a H^2 - ((c : ℝ) + d) * u * ‖a‖^2) ≤
      2 * (c * h.degree + d * k.degree) := by
  intro a m H
  have gain (x : LimitBundleFiltration X) (finite : x.HasFiniteDegree)
      (test : ∀ i, r * ‖x‖^2 ≤ localParabolicDegree (μ i) (r • x.fibre (μ i)) x)
      (w : ℝ≥0) :
      (m : ℝ) * (⟪a,w • x⟫ - w * (u : ℝ) * ‖a‖^2 / 2 - ⟪H,w • x⟫) ≤ w * x.degree := by
    rw [CatZeroCone.inner_smul_right,CatZeroCone.inner_smul_right]
    have b : (m : ℝ) * (⟪a,x⟫ - u * ‖a‖^2 / 2 - ⟪H,x⟫) ≤ x.degree :=
      sample_support μ finite test a pos
    linarith only [mul_le_mul_of_nonneg_left b w.coe_nonneg]
  have size : ‖H‖ ≤ ‖a‖ := norm_meanHNFiltration_le pos.ne' μ fun _ => norm_fibre_le ..
  have identity : ‖a‖^2 = ⟪a,c • h⟫ + ⟪a,d • k⟫ := norm_coneAdd_sq_eq_inner_add_inner ..
  have both : ⟪H,c • h⟫ + ⟪H,d • k⟫ ≤ ⟪H,a⟫ := inner_add_inner_le ..
  rw [dist_sq_eq,CatZeroCone.inner_comm a H]
  linarith only [gain h left hit c,gain k right hit' d,congrArg (fun e => (m : ℝ)*e) identity,
    mul_le_mul_of_nonneg_left both m.coe_nonneg,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (CatZeroCone.norm_nonneg _) size 2) m.coe_nonneg]

end JetGeometry
