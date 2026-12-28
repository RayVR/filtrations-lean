import FibreSamples

/-!
# Testing the fibres of another filtration

At a point of full contact, a small weight in any direction
recovers the global inner product to first order. This estimate
does not require the second filtration to have finite degree.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {I : Type} [Fintype I] [Nonempty I]
  {s : OnePoint K} {h : LimitBundleFiltration X} {r : ℝ≥0}

/-- Compare two weights by the Lipschitz inequality. The distance
between the two fibres is at most the global distance. -/
theorem contact_support (hit : r * ‖h‖^2 ≤ localParabolicDegree s (r • h.fibre s) h)
    (a : LimitBundleFiltration X) :
    r * (⟪a,h⟫ - ‖a‖^2 / 2) ≤ localParabolicDegree s (r • a.fibre s) h := by
  have lip := localParabolicDegree_sub_sub_le s (r • h.fibre s) (r • a.fibre s) h 0
  have zero (y : X) : localParabolicDegree s y 0 = 0 := by
    rw [localParabolicDegree,BusemannPairing.zero_left]
  rw [zero,zero,sub_zero,sub_zero,dist_smul_smul,← CatZeroCone.norm_def,mul_assoc] at lip
  have estimate : dist (h.fibre s) (a.fibre s) * ‖h‖ ≤ ‖h‖^2 - (⟪a,h⟫ - ‖a‖^2 / 2) := by
    refine (mul_le_mul_of_nonneg_right (dist_fibre_le ..) (CatZeroCone.norm_nonneg h)).trans ?_
    rw [dist_comm]
    linarith only [two_mul_le_add_sq (dist a h) ‖h‖,dist_sq_eq a h]
  linarith only [lip,hit,mul_le_mul_of_nonneg_left estimate r.coe_nonneg]

/-- For a common contact scale r, use the smaller scale r times
u at the sample. The two losses come from the quadratic error
and the degree of the test filtration. -/
theorem sample_support (μ : I ↪ OnePoint K) (finite : h.HasFiniteDegree)
    (hit : ∀ i, r * ‖h‖^2 ≤ localParabolicDegree (μ i) (r • h.fibre (μ i)) h)
    (a : LimitBundleFiltration X) {u : ℝ≥0} (pos : 0 < r*u) :
    let m := ((Fintype.card I : ℝ≥0) * (r*u) : ℝ≥0)
    let H := meanHNFiltration (fun i => a.fibre (μ i)) μ (r*u)
    (m : ℝ) * (⟪a,h⟫ - u * ‖a‖^2 / 2 - ⟪H,h⟫) ≤ h.degree := by
  intro m H
  let z := fun i => (r*u) • a.fibre (μ i)
  have each (i : I) : ((r*u : ℝ≥0) : ℝ) * (⟪a,h⟫ - u * ‖a‖^2 / 2) ≤
      localParabolicDegree (μ i) (z i) h := by
    have gain := contact_support (hit i) (u • a)
    rw [fibre_smul,smul_smul,CatZeroCone.inner_smul_left,CatZeroCone.norm_smul] at gain
    unfold z
    rw [NNReal.coe_mul]
    convert gain using 1
    ring
  have lower := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← mul_assoc,
    ← NNReal.coe_natCast,← NNReal.coe_mul] at lower
  have upper := (isGradientOn_hnFiltration μ z).le_inner h finite
  rw [parabolicDegree] at upper
  have mp : 0 < m := mul_pos (by positivity) pos
  have scale : (m : ℝ) * ⟪H,h⟫ = ⟪hnFiltration μ z,h⟫ := by
    change (m : ℝ) * ⟪m⁻¹ • hnFiltration μ z,h⟫ = _
    rw [CatZeroCone.inner_smul_left,NNReal.coe_inv,mul_inv_cancel_left₀ (by exact_mod_cast mp.ne')]
  rw [mul_sub,scale]
  unfold m
  linarith

end JetGeometry
