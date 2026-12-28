import ResidueBudget

/-!
# Variation inside a residue disc

A test with maximal value compares the local pairing at its
centre with a pairing against the whole curve. The degree loss
at the prime bounds the defect. The square root of this loss
controls the change of the local pairing between congruent centres.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {T : OnePoint (𝓞 F) → A → ℝ → Prop} {Ω : LimitBundleFiltration A}
  {d : ℝ} {r : ℝ≥0} {u v : A} {s t : 𝓞 F}

private theorem difference {X : Type*} [CatZeroCone X] (B : BusemannPairing X 1)
    (x y z : X) {δ : ℝ} (le : B.defect x y ≤ δ) :
    |B.pair z x - B.pair z y| ≤ ‖z‖ * Real.sqrt (2*δ) := by
  have a := B.sub_sub_le_sqrt z 0 x y
  have b := B.sub_sub_le_sqrt 0 z x y
  simp only [B.zero_left,sub_zero,zero_sub,one_mul,← CatZeroCone.norm_def] at a b
  rw [dist_comm 0 z, ← CatZeroCone.norm_def] at b
  have h : |B.pair z x - B.pair z y| ≤ ‖z‖ * Real.sqrt (2 * B.defect x y) :=
    abs_le.mpr ⟨by linarith,a⟩
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith)) (CatZeroCone.norm_nonneg _))

variable (𝔭 : HeightOneSpectrum (𝓞 F))

/-- Error relative to the same reference value throughout a disc. -/
theorem disc_error (h : Ω.MeetsConditions T d) (norm : ‖u‖ = ‖Ω‖)
    (hit : T s (r • u) (r * ‖Ω‖^2)) (η : A) :
    |(𝔭.discPairing s).pair (const η) (r • Ω) - 𝔭.pairing.pair η (r • u)| ≤
      ‖η‖ * Real.sqrt (2 * (r * (d - (𝔭.redBundleFiltration Ω).degree))) := by
  let B := 𝔭.discPairing (G := A) s
  have cost : r * ‖Ω‖^2 - d ≤ localParabolicDegree (s : F) (r • u) Ω - Ω.degree :=
    h.sub_le hit
  have localBound : localParabolicDegree (s : F) (r • u) Ω +
      (𝔭.redBundleFiltration Ω).degree ≤ B.pair Ω (const (r • u)) + Ω.degree :=
    𝔭.localParabolicDegree_add_degree_le h.finite
  have gain : r * ‖Ω‖^2 - (d - (𝔭.redBundleFiltration Ω).degree) ≤ B.pair Ω (const (r • u)) := by linarith
  have le : B.defect (r • Ω) (const (r • u)) ≤ r * (d - (𝔭.redBundleFiltration Ω).degree) := by
    unfold BusemannPairing.defect
    rw [norm_const,CatZeroCone.norm_smul,CatZeroCone.norm_smul,
      norm,B.smul_left]
    linarith [mul_le_mul_of_nonneg_left gain r.coe_nonneg]
  have ans := difference B _ _ (const η) le
  rwa [norm_const,show B = 𝔭.discPairing s from rfl,𝔭.discPairing_const] at ans

/-- For congruent centres and the same scalar, vanishing degree
loss gives equality of the local pairings. The estimate also
applies to primes where the degree decreases. -/
theorem congruent_error (h : Ω.MeetsConditions T d) (nu : ‖u‖ = ‖Ω‖) (nv : ‖v‖ = ‖Ω‖)
    (left : T s (r • u) (r * ‖Ω‖^2)) (right : T t (r • v) (r * ‖Ω‖^2))
    (congr : 𝔭.toResidue s = 𝔭.toResidue t) (η : A) :
    |𝔭.pairing.pair η (r • u) - 𝔭.pairing.pair η (r • v)| ≤
      2 * ‖η‖ * Real.sqrt (2 * (r * (d - (𝔭.redBundleFiltration Ω).degree))) := by
  have a := disc_error 𝔭 h nu left η
  have b := disc_error 𝔭 h nv right η
  rw [𝔭.discPairing_congr congr] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith

end JetGeometry
