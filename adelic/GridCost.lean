import SampleCost
import ProjectionSamples

/-!
# The points of the degree test can be prescribed

A single finite marked approximation supplies the weights for
every sufficiently large sample of a given mass. At its old
marks use zero. The total payment for the excluded points is
at most their number times the scale times a fixed constant.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

variable {S : Set (OnePoint F)} {D : ℝ}

local notation "m(" J "," t ")" => ((Fintype.card J : ℝ) * (t : ℝ))

variable {J : Type} [Fintype J]

/-- A finite estimate for any two configurations. The sample
need not avoid the original marks. -/
theorem cost_on_grid (price : Ω.DegreeLE D)
    (ν : I ↪ OnePoint F) {z : I → A} (hz : ∀ i, ∃ b, HeightLE (z i) b)
    (c : ℝ≥0) (μ : J ↪ OnePoint F) {t : ℝ≥0}
    (small : t * c * Nat.card I ≤ 1 + t*c) :
    let a := c • hnFiltration ν z
    ∃ x : J → A, (∀ j, ∃ b, HeightLE (x j) b) ∧
      2 * (sampleCost Ω μ x t - D) ≤ m(J,t) * dist Ω a ^ 2 +
        Fintype.card I * (t * |2 * ⟪Ω,a⟫ - ‖a‖^2|) := by
  classical
  intro a
  let q := 2 * ⟪Ω,a⟫ - ‖a‖^2
  let loss := (t : ℝ) * |q|
  let x (j) := if μ j ∈ Set.range ν then 0 else a.fibre (μ j)
  have total : (∑ j : J, if μ j ∈ Set.range ν then loss else 0) ≤ Fintype.card I * loss := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sample_overlap ν μ)
      (by unfold loss; positivity)
  have each (j : J) : t * q - (if μ j ∈ Set.range ν then loss else 0) ≤
      localScore Ω (μ j) t (x j) := by
    unfold x
    split
    · have h := mul_le_mul_of_nonneg_left (le_abs_self q) t.coe_nonneg
      simpa [loss,localScore,localParabolicDegree_zero_left] using sub_nonpos.mpr h
    next off =>
      rw [sub_zero]
      exact score_off_marks (z := z) off small
  refine ⟨x,fun j => ?_,?_⟩
  · unfold x
    split
    · exact ⟨0,heightLE_zero⟩
    next off =>
      unfold a
      rw [fibre_smul]
      exact height_smul_finite (finite_height_fibre off hz) _
  have lower := Finset.sum_le_sum (s := Finset.univ) fun j _ => each j
  simp only [localScore,Finset.sum_sub_distrib,← Finset.mul_sum _ _ (2:ℝ),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lower
  have upper := parabolicDegree_le_inner_hnFiltration μ (fun j => t • x j)
    (degreeLE_iff.mp price).1
  rw [parabolicDegree] at upper
  rw [sampleCost,dist_sq_eq]
  unfold loss q at total lower
  linarith only [upper,price.degree_le,lower,total]

/-- A fixed mass and tolerance determine the maximum scale.
The choice of sample points is unrestricted. -/
theorem uniform_sample_cost (mem : Ω ∈ heightClosure A) (price : Ω.DegreeLE D)
    {M ε : ℝ} (mp : 0 < M) (ep : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ {J : Type} [Fintype J] [Nonempty J] (μ : J ↪ OnePoint F) {t : ℝ≥0},
        m(J,t) = M → t ≤ δ →
        ∃ x : J → A, (∀ j, ∃ b, HeightLE (x j) b) ∧ sampleCost Ω μ x t < D + ε := by
  obtain ⟨a,⟨I,f,ν,z,c,hz,rfl⟩,near⟩ :=
    Metric.mem_closure_iff.mp mem (Real.sqrt (ε/M)) (by positivity)
  let a := c • hnFiltration ν z
  let K := (Fintype.card I : ℝ) * |2 * ⟪Ω,a⟫ - ‖a‖^2|
  have nn : 0 ≤ K := by unfold K; positivity
  let r := (c * Nat.card I + 1)⁻¹
  let δ := (ε / (K+1)).toNNReal
  have rp : 0 < r := by unfold r; positivity
  have dp : 0 < δ := Real.toNNReal_pos.mpr (by positivity)
  refine ⟨min r δ,lt_min rp dp,?_⟩
  intro J g ne μ t eq le
  have small : t * c * Nat.card I ≤ 1 + t*c := by
    rw [mul_assoc]
    exact le_add_right ((mul_le_mul_of_nonneg_right (le.trans (min_le_left ..)) zero_le).trans
      (inv_mul_le_one_of_le₀ le_self_add zero_le))
  obtain ⟨x,hx,cost⟩ := cost_on_grid price ν hz c μ small
  rw [eq] at cost
  have old : (t : ℝ) * K ≤ ε := by
    have lt := NNReal.coe_le_coe.mpr (le.trans (min_le_right ..))
    unfold δ at lt
    rw [Real.coe_toNNReal _ (by positivity),le_div_iff₀ (by positivity)] at lt
    linarith only [lt,t.coe_nonneg]
  have close : M * dist Ω a ^ 2 < ε := by
    rw [mul_comm,← lt_div_iff₀ mp]
    exact (pow_lt_pow_left₀ near dist_nonneg (by decide : 2 ≠ 0)).trans_eq
      (Real.sq_sqrt (by positivity))
  refine ⟨x,hx,?_⟩
  unfold K a at old
  unfold a at close
  linarith only [cost,old,close]

end JetGeometry
