import ProjectionBound

/-!
# The degree inside the quadratic estimate

The mean uses the filtration of a finite marked system.
The variational identity for that filtration bounds the
sum of three costs. They are the norm of the mean, the
deviations at the marks and twice the degree of the mean.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F J : Type} [Field F] [NumberField F] [Fintype J] [Nonempty J]
  {A : FiltrationCone F} (μ : J ↪ OnePoint F) (x : J → A) {t : ℝ≥0}

local notation "H" => meanHNFiltration x μ t
local notation "m" => (((Fintype.card J : ℝ≥0) * t) : ℝ≥0)

omit [Nonempty J] in
/-- The normalized mean always has a genuine finite degree. -/
theorem finite_mean (μ : J ↪ OnePoint F) (x : J → A) (t : ℝ≥0) :
    (meanHNFiltration x μ t).HasFiniteDegree :=
  ⟨_,((isGradientOn_hnFiltration μ (fun i => t • x i)).mem.degreeLE).smul _⟩

private theorem mean_pairing (pos : 0 < t) :
    (m : ℝ) * ‖H‖^2 + (H).degree ≤ ∑ i, t * ⟪(H).fibre (μ i),x i⟫ := by
  let z := fun i => t • x i
  let U := hnFiltration μ z
  have mp : 0 < m := by positivity
  have mr : 0 < (m : ℝ) := by exact_mod_cast mp
  have scaled : m • (H) = U := by
    unfold meanHNFiltration
    rw [smul_smul,mul_inv_cancel₀ mp.ne',one_smul]
  have finite : U.HasFiniteDegree := (isGradientOn_hnFiltration μ z).mem
  have price : (m : ℝ) * (H).degree ≤ U.degree := by
    have le : (H).degree ≤ ((m⁻¹ : ℝ≥0) : ℝ) * U.degree :=
      (finite.degreeLE.smul (m⁻¹)).degree_le
    rw [NNReal.coe_inv,← div_eq_inv_mul] at le
    exact (mul_comm _ _).trans_le ((le_div_iff₀ mr).mp le)
  have gain : ‖U‖^2 + U.degree ≤ ∑ i, localParabolicDegree (μ i) (z i) U :=
    le_sub_iff_add_le.mp (isGradientOn_hnFiltration μ z).norm_sq_le
  have each (i) : localParabolicDegree (μ i) (z i) U ≤
      (m : ℝ) * (t * ⟪(H).fibre (μ i),x i⟫) := by
    refine (localParabolicDegree_le_inner_fibre ..).trans_eq ?_
    unfold z
    rw [← scaled,fibre_smul,CatZeroCone.inner_smul_left,CatZeroCone.inner_smul_right]
  have bound := gain.trans (Finset.sum_le_sum fun i _ => each i)
  have size : ‖U‖ = (m : ℝ) * ‖H‖ := by rw [← scaled,CatZeroCone.norm_smul]
  rw [size,← Finset.mul_sum] at bound
  apply le_of_mul_le_mul_left _ mr
  linarith only [bound,price]

/-- The sum of the squared deviations and the degree term
measure the slack in the root mean square bound. -/
theorem mean_square (pos : 0 < t) :
    (m : ℝ) * ‖H‖^2 + 2*(H).degree + (∑ i, t * dist (x i) ((H).fibre (μ i))^2) ≤
      ∑ i, t * ‖x i‖^2 := by
  have each (i) : t * dist (x i) ((H).fibre (μ i))^2 + 2 * (t * ⟪(H).fibre (μ i),x i⟫) =
      t * ‖x i‖^2 + t * ‖H‖^2 := by
    rw [dist_comm,dist_sq_eq,norm_fibre]
    ring
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum _ _ (2 : ℝ),Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← mul_assoc,← NNReal.coe_natCast,← NNReal.coe_mul] at eq
  linarith only [eq,mean_pairing μ x pos]

end JetGeometry
