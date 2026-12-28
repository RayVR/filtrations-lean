import New.ModP.ParabolicBundle.HNFiltration.Basic

/-!
# Uniform estimates for means of fibres

The sample can meet the old marks. At each such point use the
norm bound on the local degree in place of full contact. Replacing
the observations changes the result by at most the average error.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
  {t : ℝ≥0} {Ω Ψ : LimitBundleFiltration X}

/-- Each observation enters with weight one divided by the
sample size. This estimate needs no degree bound. -/
theorem mean_stability (μ : J ↪ OnePoint K) (x y : J → X) (pos : 0 < t) :
    dist (meanHNFiltration x μ t) (meanHNFiltration y μ t) ≤
      (∑ j, dist (x j) (y j)) / Fintype.card J := by
  unfold meanHNFiltration
  rw [dist_smul_smul]
  grw [dist_hnFiltration_le]
  simp only [dist_smul_smul,← Finset.mul_sum,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_natCast]
  have nz : (t : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [mul_inv, mul_assoc,inv_mul_cancel_left₀ nz,← div_eq_inv_mul]

/-- The local degree is bounded below even at a marked point. -/
private theorem local_lower (Ω : LimitBundleFiltration X) (s : OnePoint K) (t : ℝ≥0) :
    -(t * ‖Ω‖^2) ≤ localParabolicDegree s (t • Ω.fibre s) Ω := by
  have h := localParabolicDegree_sub_le_norm_mul_dist s (t • Ω.fibre s) 0 Ω
  have zero : localParabolicDegree s (t • Ω.fibre s) 0 = 0 := by
    rw [localParabolicDegree,BusemannPairing.zero_left]
  rw [zero,zero_sub,CatZeroCone.norm_smul,dist_comm,← CatZeroCone.norm_def] at h
  apply neg_le.mp
  rw [sq,← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_fibre_le ..) t.coe_nonneg) (CatZeroCone.norm_nonneg _))

omit [Field K] [Infinite K] [Nonempty J] in
open Classical in
/-- Distinct samples can meet at most one point per old mark. -/
theorem sample_overlap (ν : I ↪ OnePoint K) (μ : J ↪ OnePoint K) :
    (Finset.univ.filter fun j => μ j ∈ Set.range ν).card ≤ Fintype.card I := by
  let B := Finset.univ.filter fun j => μ j ∈ Set.range ν
  have sub : B.image μ ⊆ Finset.univ.image ν := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨i,eq⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩
  simpa only [Finset.card_image_of_injective _ μ.injective,
    Finset.card_image_of_injective _ ν.injective,Finset.card_univ] using Finset.card_le_card sub

/-- At most one observation per old mark can lose full contact.
No separation between the marks and the sample is required. -/
theorem sample_distance_sq (ν : I ↪ OnePoint K) (μ : J ↪ OnePoint K) (pos : 0 < t)
    (finite : Ω.HasFiniteDegree)
    (hit : ∀ s ∉ Set.range ν, t * ‖Ω‖^2 ≤ localParabolicDegree s (t • Ω.fibre s) Ω) :
    dist Ω (meanHNFiltration (fun j => Ω.fibre (μ j)) μ t)^2 ≤
      2 * (Ω.degree + Fintype.card I * (2*t*‖Ω‖^2)) / ((Fintype.card J : ℝ)*t) := by
  classical
  have card := sample_overlap ν μ
  let loss := 2 * (t : ℝ) * ‖Ω‖^2
  have total : (∑ j : J, if μ j ∈ Set.range ν then loss else 0) ≤ Fintype.card I * loss := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by unfold loss; positivity)
  have each (j : J) : t * ‖Ω‖^2 - (if μ j ∈ Set.range ν then loss else 0) ≤
      localParabolicDegree (μ j) (t • Ω.fibre (μ j)) Ω := by
    split
    · unfold loss
      linarith only [local_lower Ω (μ j) t]
    next off => simpa using hit (μ j) off
  have gain := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at gain
  rw [← NNReal.coe_natCast (Fintype.card J),← NNReal.coe_mul]
  refine dist_meanHNFiltration_sq_le pos.ne' finite le_rfl (fun _ => norm_fibre_le ..) ?_
  rw [parabolicDegree,NNReal.coe_mul,NNReal.coe_natCast]
  unfold loss at gain total
  linarith

end JetGeometry
