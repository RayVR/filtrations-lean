import AdelicContact
import HNReconstruction

/-!
# A first order test at the zero weight

One equality in the direction of the fibre bounds the error in
every other direction by a quadratic function. Approximation
then gives a first order estimate for the entire closed cone.
The same radius works at all but finitely many points.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone RankModule Filter
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

section

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {s : OnePoint K} {h : LimitBundleFiltration X} {r : ℝ≥0}

/-- One full contact at scale r gives an error at most
the squared norm divided by 2r in every direction. -/
theorem quadratic_contact (hit : r * ‖h‖^2 ≤ localParabolicDegree s (r • h.fibre s) h)
    (z : X) : 2*r*(⟪h.fibre s,z⟫ - localParabolicDegree s z h) ≤ ‖z‖^2 := by
  have lip := localParabolicDegree_sub_sub_le s (r • h.fibre s) z h 0
  have zero (y : X) : localParabolicDegree s y 0 = 0 := by
    rw [localParabolicDegree,BusemannPairing.zero_left]
  rw [zero,zero,sub_zero,sub_zero,← CatZeroCone.norm_def] at lip
  have size := two_mul_le_add_sq (dist (r • h.fibre s) z) ((r : ℝ)*‖h‖)
  rw [dist_sq_eq,CatZeroCone.norm_smul,mul_pow,mul_pow,CatZeroCone.inner_smul_left] at size
  have bound := pow_le_pow_left₀ (CatZeroCone.norm_nonneg _) (norm_fibre_le h s) 2
  linarith only [size,mul_le_mul_of_nonneg_left bound (sq_nonneg (r : ℝ)),
    mul_le_mul_of_nonneg_left (hit.trans (sub_le_iff_le_add.mp lip)) r.coe_nonneg]

/-- Replacing a filtration by a nearby one changes the error
by at most twice the distance times the norm of the weight. -/
theorem contact_error_change (s : OnePoint K) (z : X) (a b : LimitBundleFiltration X) :
    ⟪a.fibre s,z⟫ - localParabolicDegree s z a ≤
      ⟪b.fibre s,z⟫ - localParabolicDegree s z b + 2 * dist a b * ‖z‖ := by
  have first := (inner_sub_inner_le z (a.fibre s) (b.fibre s)).trans
    (mul_le_mul_of_nonneg_left (dist_fibre_le a b s) (CatZeroCone.norm_nonneg _))
  have second := localParabolicDegree_sub_le_norm_mul_dist s z b a
  rw [dist_comm] at second
  rw [CatZeroCone.inner_comm _ z,CatZeroCone.inner_comm _ z]
  linarith only [first,second]

end

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A} {ε : ℝ}

/-- Uniform first order contact holds even when the limit has
no finite degree bound. The finite exceptional set may depend
on the tolerance, but it is independent of the weight. -/
theorem first_order_contact (member : Ω ∈ hnClosure A) (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in cofinite, ∀ z : A, ‖z‖ ≤ δ →
      ⟪Ω.fibre s,z⟫ - localParabolicDegree s z Ω ≤ ε * ‖z‖ := by
  obtain ⟨_,⟨I,fin,ν,x,c,rfl⟩,close⟩ := Metric.mem_closure_iff.mp member (ε/4) (by positivity)
  let h := hnFiltration ν x
  let r := (Nat.card I + 1 : ℝ≥0)⁻¹
  have rp : 0 < (r : ℝ) := by unfold r; positivity
  have scale : r * Nat.card I ≤ 1+r :=
    le_add_right (inv_mul_le_one_of_le₀ le_self_add zero_le)
  refine ⟨r*ε / ((c : ℝ)+1),by positivity,?_⟩
  have outside : ∀ᶠ s in cofinite, s ∉ Set.range ν :=
    eventually_cofinite.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using Set.finite_range ν)
  filter_upwards [outside] with s off
  intro z small
  have price : (c : ℝ) * ‖z‖ ≤ r*ε := by
    linarith only [(le_div_iff₀ (by positivity : 0 < (c : ℝ)+1)).mp small,
      CatZeroCone.norm_nonneg z]
  have estimate : ⟪(c • h).fibre s,z⟫ - localParabolicDegree s z (c • h) ≤ ε/2 * ‖z‖ := by
    rw [fibre_smul,CatZeroCone.inner_smul_left,localParabolicDegree_smul_right]
    apply le_of_mul_le_mul_left _ rp
    have hit := quadratic_contact (adelic_full_contact x off scale) z
    change 2*r*(⟪h.fibre s,z⟫ - localParabolicDegree s z h) ≤ ‖z‖^2 at hit
    linarith only [mul_le_mul_of_nonneg_left hit c.coe_nonneg,
      mul_le_mul_of_nonneg_right price (CatZeroCone.norm_nonneg z)]
  refine (contact_error_change s z Ω (c • h)).trans ?_
  change dist Ω (c • h) < ε/4 at close
  linarith only [estimate,mul_le_mul_of_nonneg_right close.le (CatZeroCone.norm_nonneg z)]

end JetGeometry
