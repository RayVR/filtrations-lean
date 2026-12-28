import PublicPencil
import TaylorSpecialization

/-!
# A collision of independent information at one residue

If the two fibres are the information points of a uniform pair,
then the reduced fibre at the common residue cannot pair fully
with both. The excess gives a lower bound on the loss of degree.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A} {a c : κ → DigitProfile} {W : SampleSpace → κ ⊕ κ → 𝓞 F}
  (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "P" => linearPolynomialCoords κ
local notation "Δ" => PolynomialCoords.orbitDegreeBound (Sum.elim a c) (P)
local notation "redΩ" => (𝔭.redBundleFiltration Ω)

/-- Two tests in the same residue class require the same reduced
fibre. The total of their requested contacts, less the cap on
the two inner products, is at most twice the loss of degree. -/
theorem contact_collision {T : OnePoint (𝓞 F) → A → ℝ → Prop}
    {s t : 𝓞 F} {u v : A} {d b b' m : ℝ}
    (h : Ω.MeetsConditions T d) (congr : 𝔭.toResidue s = 𝔭.toResidue t)
    (x : T s u b) (y : T t v b')
    (cap : let f := (redΩ).fibre (𝔭.toResidue s)
      ⟪f,𝔭.red u⟫ + ⟪f,𝔭.red v⟫ ≤ m) :
    b + b' - m ≤ 2 * (d - (redΩ).degree) := by
  have one {r : 𝓞 F} {z : A} {q : ℝ} (hit : T r z q) :
      q - d ≤ ⟪(redΩ).fibre (𝔭.toResidue r),𝔭.red z⟫ - (redΩ).degree := by
    have cmp := (𝔭.parabolicDegree_le_redBundleFiltration h.finite
      (s := fun _ : Unit => (r : OnePoint (𝓞 F))) (Function.injective_of_subsingleton _)
      (fun _ => z)).2
    have step := (h.sum_sub_le (fun _ : Unit => hit) (Function.injective_of_subsingleton _)).trans cmp
    simp only [parabolicDegree,Fintype.sum_unique] at step
    exact step.trans (sub_le_sub (localParabolicDegree_le_inner_fibre ..) le_rfl)
  have right := one y
  rw [← congr] at right
  dsimp only at cap
  linarith [one x]

/-- At every point of the reduced curve the two inner products
with independent uniform information sum to at most the total
profile mass. -/
theorem information_cap {α β : Type} {V : SampleSpace → α} {U : SampleSpace → β}
    (curve : IsJetCurve a c W Ω) (uniform : Uniform (pair V U)) (w) :
    ⟪(redΩ).fibre w,𝔭.red (info A V)⟫ + ⟪(redΩ).fibre w,𝔭.red (info A U)⟫ ≤
      profileMass a + profileMass c := by
  let o := oppositeInfo A (pair V U)
  have neg : -(profileMass a + profileMass c) ≤
      ⟪(redΩ).fibre w,𝔭.red o⟫ := by
    calc _ = -profileMass (Sum.elim a c) := by simp [profileMass]
      _ ≤ ⟪Ω,const o⟫ := curve.le_inner fun r =>
        A.neg_profileMass_le_inner_digitPoint _ curve.isCompactlySupported
          (curve.full r).dependsOnFinite
      _ ≤ ⟪redΩ,const (𝔭.red o)⟫ := 𝔭.inner_const_le_redBundleFiltration ..
      _ ≤ _ := inner_const_le_inner_fibre ..
  exact 𝔭.inner_red_info_add_le neg uniform

/-- At two congruent points, uniform independent data force a
loss whenever their total squared norm exceeds the profile mass. -/
theorem independent_collision {α β : Type} {V : SampleSpace → α} {U : SampleSpace → β}
    {s t : 𝓞 F} (curve : IsJetCurve a c W Ω)
    (degree : Ω.degree = Δ)
    (gaps : (P).HasSmallGaps (Sum.elim a c))
    (congr : 𝔭.toResidue s = 𝔭.toResidue t) (uniform : Uniform (pair V U))
    (left : 𝔭.red (Ω.fibre (s : F)) = 𝔭.red (info A V))
    (right : 𝔭.red (Ω.fibre (t : F)) = 𝔭.red (info A U)) :
    2 * ‖Ω‖^2 - (profileMass a + profileMass c) ≤
      2 * (Ω.degree - (redΩ).degree) := by
  have hit (r : 𝓞 F) :
      IsLocalDegreeCondition (P) (Sum.elim a c) W r (‖Ω‖^2) (Ω.fibre (r : F)) := by
    rw [curve.fibre_eq,curve.norm_eq,profileNorm_sq]
    exact (curve.full r).isLocalDegreeCondition_digitPoint gaps
  rw [degree,two_mul]
  refine contact_collision 𝔭 curve.toMeetsConditions congr (hit s) (hit t) ?_
  rw [left,right]
  exact information_cap 𝔭 curve uniform _

end JetGeometry
