import MeanDegree

/-!
# Local quadratic tests for the nearest point

Each test sees just one point. Subtract the squared norm of
the test direction, with the same scale as the local term.
The sum bounds the distance of the resulting mean filtration
from the nearest point of the closed cone.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A} {t : ℝ≥0}

/-- Twice the local parabolic degree less the quadratic cost of a test. -/
def localScore (Ω : LimitBundleFiltration A) (s : OnePoint F) (t : ℝ≥0) (x : A) : ℝ :=
  2 * localParabolicDegree s (t • x) Ω - t * ‖x‖^2

/-- Approximate maximizers exist without a compactness hypothesis. -/
theorem exists_local_choice (Ω : LimitBundleFiltration A) (s : OnePoint F)
    (t : ℝ≥0) {ε : ℝ} (pos : 0 < ε) :
    ∃ x : A, ∀ y : A, localScore Ω s t y ≤ localScore Ω s t x + ε := by
  let B := Set.range (localScore Ω s t)
  have bounded : BddAbove B := by
    refine ⟨t * ‖Ω‖^2,?_⟩
    rintro _ ⟨x,rfl⟩
    have upper := localParabolicDegree_le_norm_mul_norm s (t • x) Ω
    rw [CatZeroCone.norm_smul] at upper
    unfold localScore
    linarith only [upper,mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖x‖ ‖Ω‖) t.coe_nonneg]
  obtain ⟨_,⟨x,rfl⟩,near⟩ :=
    exists_lt_of_lt_csSup (show B.Nonempty from Set.range_nonempty _) (sub_lt_self (sSup B) pos)
  exact ⟨x,fun y => (le_csSup bounded (Set.mem_range_self y)).trans (sub_lt_iff_lt_add.mp near).le⟩

variable {J : Type} [Fintype J] [Nonempty J] (μ : J ↪ OnePoint F) (x : J → A)

local notation "H" => meanHNFiltration x μ t
local notation "m" => (((Fintype.card J : ℝ≥0) * t) : ℝ≥0)

/-- A linear bound with any additive allowance D controls the
degree of the mean, its distance to the proposed answer and the
total discrepancy of the chosen weights at the sampled points. -/
theorem score_cost {D : ℝ} (pos : 0 < t)
    (bound : (∑ i, localParabolicDegree (μ i) (t • x i) Ω) ≤
      D + ⟪P,hnFiltration μ (fun i => t • x i)⟫) :
    (∑ i, localScore Ω (μ i) t (x i)) + 2*(H).degree +
      (∑ i, t * dist (x i) ((H).fibre (μ i))^2) ≤
        2 * D + (m : ℝ) * (‖P‖^2 - dist P (H)^2) := by
  have mp : 0 < m := by positivity
  have eq : ⟪P,hnFiltration μ (fun i => t • x i)⟫ = (m : ℝ) * ⟪P,H⟫ := by
    unfold meanHNFiltration
    rw [CatZeroCone.inner_smul_right,NNReal.coe_inv,
      mul_inv_cancel_left₀ (by exact_mod_cast mp.ne')]
  rw [eq] at bound
  unfold localScore
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,dist_sq_eq]
  linarith only [bound,mean_square μ x pos]

/-- A high total score forces the normalized mean near the
projection. No bound on the individual weights is necessary. -/
theorem score_distance (finite : Ω.HasFiniteDegree)
    (nearest : IsGradientOn (hnClosure A) (fun a => ⟪Ω,a⟫) P) (pos : 0 < t) :
    (∑ i, localScore Ω (μ i) t (x i)) ≤
      2 * Ω.degree + (m : ℝ) * (‖P‖^2 - dist P (H)^2) := by
  let z := fun i => t • x i
  have mem : hnFiltration μ z ∈ hnClosure A :=
    subset_closure ⟨J,inferInstance,μ,z,1,(one_smul ..).symm⟩
  have lin := (parabolicDegree_le_inner_hnFiltration μ z finite).trans (nearest.le_inner _ mem)
  rw [parabolicDegree,sub_le_iff_le_add'] at lin
  have main := score_cost μ x pos lin
  have nn : 0 ≤ ∑ i, t * dist (x i) ((H).fibre (μ i))^2 := by positivity
  linarith only [main,nn,degree_nonneg (H)]

end JetGeometry
