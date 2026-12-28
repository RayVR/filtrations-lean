import ContactExtension

/-!
# Estimating the global distance by finitely many fibres

Use the same new points for two marked bundles. Each new point
has full contact with its own fibre on both sides. Dropping the
old weights costs at most the sum of their norms. This bound is
uniform in the field and in the number of new points.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule
open scoped NNReal

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {ν : I ↪ OnePoint K} {μ : J ↪ OnePoint K} {ρ : L ↪ OnePoint K}
  {z : I → X} {v : L → X} {t : ℝ≥0}

local notation "h" => hnFiltration ν z
local notation "k" => hnFiltration ρ v
local notation "mass" => (Fintype.card J : ℝ≥0) * t
local notation "data" a:max => (fun j => t • LimitBundleFiltration.fibre a (μ j))

/-- The estimate for the unnormalized sample has no square root
loss. The old marks pay for the whole error. -/
theorem cost_of_old_marks (off : ∀ i j, ν i ≠ μ j)
    (hit : ∀ j, t * ‖h‖^2 ≤ localParabolicDegree (μ j) (t • (h).fibre (μ j)) (h)) :
    dist ((1+mass) • (h)) (hnFiltration μ (data (h))) ≤ ∑ i, ‖z i‖ := by
  let τ : I ⊕ J ↪ OnePoint K := ⟨Sum.elim ν μ,ν.injective.sumElim μ.injective off⟩
  let y := data (h)
  have size : ∑ j, ‖y j‖ ≤ ((mass : ℝ≥0) : ℝ) * ‖h‖ := by
    have le (j) : ‖y j‖ ≤ t * ‖h‖ := by
      rw [show y j = t • (h).fibre (μ j) from rfl,CatZeroCone.norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_fibre_le ..) t.coe_nonneg
    simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) fun j _ => le j
  have full : ((mass : ℝ≥0) : ℝ) * ‖h‖^2 ≤ ∑ j, localParabolicDegree (μ j) (y j) (h) := by
    simpa [mul_assoc,y] using Finset.sum_le_sum (s := Finset.univ) fun j _ => hit j
  have union : ⇑τ = Sum.elim ν μ := rfl
  have added := extend_full_contact union size full
  have remove : hnFiltration μ y = hnFiltration τ (Sum.elim (fun _ => 0) y) := by
    refine hnFiltration_comp_of_eq_zero τ (Sum.elim (fun _ => 0) y) (.inr : J ↪ I ⊕ J) ?_
    rintro (i | j) hj
    · rfl
    exact (hj ⟨j,rfl⟩).elim
  have bound := dist_hnFiltration_le τ (Sum.elim z y) (Sum.elim (fun _ => 0) y)
  rw [added,← remove] at bound
  simpa [← CatZeroCone.norm_def] using bound

/-- The marked sets can have different sizes and may overlap. -/
theorem mark_distance_bound (off : ∀ i j, ν i ≠ μ j) (off' : ∀ i j, ρ i ≠ μ j)
    (hit : ∀ j, t * ‖h‖^2 ≤ localParabolicDegree (μ j) (t • (h).fibre (μ j)) (h))
    (hit' : ∀ j, t * ‖k‖^2 ≤ localParabolicDegree (μ j) (t • (k).fibre (μ j)) (k)) :
    t * (∑ j, (dist (h) (k) - dist ((h).fibre (μ j)) ((k).fibre (μ j)))) + dist (h) (k) ≤
      (∑ i, ‖z i‖) + ∑ i, ‖v i‖ := by
  have b := dist_triangle4_left (hnFiltration μ (data (h))) (hnFiltration μ (data (k)))
    ((1+mass) • (h)) ((1+mass) • (k))
  rw [dist_smul_smul,dist_comm _ ((1+mass) • (h)),dist_comm _ ((1+mass) • (k))] at b
  have right := b.trans (add_le_add (dist_hnFiltration_le ..)
    (add_le_add (cost_of_old_marks off hit) (cost_of_old_marks off' hit')))
  simp only [dist_smul_smul,← Finset.mul_sum,NNReal.coe_add,NNReal.coe_one,
    NNReal.coe_mul,NNReal.coe_natCast] at right
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith

end JetGeometry
