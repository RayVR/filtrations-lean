import LocalScore

/-!
# A finite error estimate for local optimization

Compare independent local choices with the fibres of one
scaled finite filtration h. The cost of its old marks is
proportional to their fraction in the sample. The remaining
geometric error is the gap in the projection problem at h.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J] [Nonempty J]
  {A : FiltrationCone F} {Ω P : LimitBundleFiltration A} {t c : ℝ≥0} {ε : ℝ}
  {ν : I ↪ OnePoint F} {z : I → A}

local notation "h" => hnFiltration ν z
local notation "a" => (c • (h))
local notation "q" => (2 * ⟪Ω,a⟫ - ‖a‖^2)

/-- A scaled finite system supplies a lower bound at every unmarked point. -/
theorem score_off_marks {p : OnePoint F}
    (off : p ∉ Set.range ν) (small : t * c * Nat.card I ≤ 1 + t*c) :
    t * (q) ≤ localScore Ω p t ((a).fibre p) := by
  have low := pairing_le_local Ω (norm_fibre (h) p) (adelic_full_contact z off small)
  rw [NNReal.coe_mul] at low
  rw [localScore,norm_fibre,fibre_smul,smul_smul,CatZeroCone.inner_smul_right]
  linarith only [low]

variable (μ : J ↪ OnePoint F) (x : J → A)

/-- The local score at each chosen weight need only be within
t ε of the optimum. The old and new sets of points may overlap. -/
theorem projection_error (finite : Ω.HasFiniteDegree)
    (nearest : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P)
    (pos : 0 < t)
    (small : t * c * Nat.card I ≤ 1 + t*c)
    (near : ∀ j y, localScore Ω (μ j) t y ≤ localScore Ω (μ j) t (x j) + t*ε) :
    dist P (meanHNFiltration x μ t)^2 ≤
      ‖P‖^2 - (q) + ε + (2*Ω.degree + Fintype.card I * (t * |q|)) / ((Fintype.card J : ℝ)*t) := by
  classical
  let loss := (t : ℝ) * |q|
  have total : (∑ j : J, if μ j ∈ Set.range ν then loss else 0) ≤ Fintype.card I * loss := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sample_overlap ν μ)
      (by unfold loss; positivity)
  have each (j : J) : t * (q) - (if μ j ∈ Set.range ν then loss else 0) ≤
      localScore Ω (μ j) t (x j) + t*ε := by
    split
    · refine le_trans ?_ (near j 0)
      have le := mul_le_mul_of_nonneg_left (le_abs_self (q)) t.coe_nonneg
      simpa [loss,localScore,localParabolicDegree_zero_left] using sub_nonpos.mpr le
    next off =>
      rw [sub_zero]
      exact (score_off_marks (z := z) (Ω := Ω) off small).trans (near j _)
  have lower := Finset.sum_le_sum (s := Finset.univ) fun j _ => each j
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul] at lower
  have upper := score_distance μ x finite nearest pos
  rw [NNReal.coe_mul,NNReal.coe_natCast] at upper
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  unfold loss at total lower
  linarith only [total,lower,upper]

end JetGeometry
