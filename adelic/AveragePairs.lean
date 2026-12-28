import AverageConvex

/-!
# The two-column test after a change of scale

The test with a reference column recovers a normal mixture
before the normalization of a model.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House

namespace HeightGeometry.Scales
variable {O : Type} [CommRing O] {I J : Type} [Fintype I] [Fintype J]
  (J₀ : ConvexLogVolume O) (p : Matrix I J O) (s : J → Label)
  {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
local notation "V" => ((Site →₀ ℝ) × ℝ)
open Lines
variable (H : GaussianLogVolume O)
  (g : LocalPerm) (ξ : Site →₀ ℝ) (x z : ℝ)
local notation "Q(" ξ ")" => (NNReal.mk (siteVariance ξ) siteVariance_nonneg)
local notation "one₀" => (1 : Matrix Unit Unit O)
local notation "pair(" a "," b ")" =>
  (Sum.elim (fun _ : Unit => (a : Label)) (fun _ : Unit => ((0,b) : Label)))

theorem path_pair (a : Label) (y : ℝ) (v : ℝ≥0) :
    path pair(a,y) v = pair((changeScale v a),y) := by
  funext i
  cases i
  · rfl
  exact Prod.ext (smul_zero _) rfl

include small in
theorem pair_integrable (a : Label) (y : ℝ) :
    Integrable (fun v => J₀.pairLogVolume (changeScale v a) y) ρ := by
  have h := volume_integrable J₀ (one₀).bordered pair(a,y) small
    (Matrix.bordered_mulVec_surjective _)
  simp_rw [path_pair] at h
  exact h

include small avg in
theorem averaged_pair (a : Label) (y : ℝ) :
    (averageConvex J₀ small avg).pairLogVolume a y =
      ∫ v, J₀.pairLogVolume (changeScale v a) y ∂ρ := by
  change (averageVolume J₀ small avg).vol (one₀).bordered pair(a,y) = _
  rw [averaged _ _ _ small avg (Matrix.bordered_mulVec_surjective _)]
  simp_rw [path_pair]
  rfl

include small avg in
theorem averaged_homogeneous (onto : Function.Surjective p.mulVec)
    (c : ℝ≥0) (pos : 0 < c) :
    (averageConvex H.toConvexLogVolume small avg).vol p (c • s) =
      c * (averageConvex H.toConvexLogVolume small avg).vol p s := by
  unfold averageConvex
  dsimp only
  rw [averaged _ _ _ small avg onto,averaged _ _ _ small avg onto]
  simp_rw [path_dilate,H.homogeneous onto c pos,integral_const_mul]

theorem scaled_variance (v : ℝ≥0) :
    Q(((NNReal.sqrt v:ℝ) • ξ)) = v * Q(ξ) := by
  apply NNReal.eq
  change siteVariance ((NNReal.sqrt v:ℝ) • ξ) = (v:ℝ) * siteVariance ξ
  rw [siteVariance_smul,sq,← NNReal.coe_mul,NNReal.mul_self_sqrt]

include small avg in
theorem averaged_upper (u : V) :
    (averageConvex H.toConvexLogVolume small avg).pairLogVolume (frame g u) 0 ≤ laplace u := by
  rw [averaged_pair]
  refine (integral_mono_ae (pair_integrable _ small _ _) (integrable_const (laplace u))
    ?_).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  filter_upwards [small] with v e
  rw [path_frame]
  refine (H.pairLogVolume_zero_le _ _).trans (Real.exp_le_exp.mpr ?_)
  change u.2 + siteVariance ((NNReal.sqrt v:ℝ) • u.1) / 2 ≤ u.2 + siteVariance u.1 / 2
  rw [siteVariance_smul,sq,← NNReal.coe_mul,NNReal.mul_self_sqrt]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_of_le_one_left siteVariance_nonneg (by exact_mod_cast e)

end HeightGeometry.Scales
