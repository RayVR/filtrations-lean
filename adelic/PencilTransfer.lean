import PencilBound
import LiftVariation

/-!
# Consequences for local conditions and height bounds

The same estimate controls approximation of a fibre and the
price of several conditions on Taylor coefficients. In the
second application the right side keeps the fibre norm.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone FiltrationCone Filter Topology Finset
  ParabolicBundle
open scoped NNReal RealInnerProductSpace House

namespace HeightGeometry.Rate

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {I : Type} [Fintype I] {b : I → OnePoint (𝓞 F)} {s : 𝓞 F}
  {ν : I ↪ OnePoint F} (integral : ∀ i, ν i = (b i).map (algebraMap _ F))
  (off : ↑(s : F) ∉ Set.range ν) {Λ : ℝ≥0}
local notation "outAt(" z ")" => (LimitBundleFiltration.fibre (hnFiltration ν z) (s : F))
local notation "H(" x ")" => (lipschitzHeight Λ x)


include integral off in
theorem near_fibre {N : ℝ≥0} (one : 1 ≤ N)
    (cap : ∀ i : Option I, ‖(i.elim (.some s) b).elim 0 id‖₊ ≤ N)
    {x : I → X} {r D : I → ℝ} (bounds : ∀ i, NearHeightLE (r i) (x i) (D i)) :
    NearHeightLE (∑ i, r i) outAt(x) ((∑ i, D i) +
      ((Fintype.card I:ℝ)+1)^3 * Real.log (2*N)/2 * ∑ i, ‖x i‖^2) := by
  intro R
  have le := pencil_bound (Λ := R) integral off one cap x
  have h := sum_le_sum (s := univ) fun i _ => bounds i R
  rw [sum_add_distrib,← mul_sum] at h
  have sq := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖x i‖)
  rw [card_univ] at sq
  have credit : 0 ≤ pencilCorrection I (∑ i, ‖x i‖) ‖outAt(x)‖ := by
    unfold pencilCorrection
    positivity
  have nn : 0 ≤ Real.log (2*N) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two one)
  have price : 0 ≤ ((Fintype.card I:ℝ)+1)^2 * Real.log (2*N)/2 := by positivity
  linarith only [le,h,mul_le_mul_of_nonneg_left sq price,mul_nonneg price credit]

open ModP DigitProfile Discrete

variable {κ : Type} [Fintype κ] {P : SpectralMeasure.PolynomialCoords κ}
  {a : κ → DigitProfile} {W : SampleSpace → κ → 𝓞 F} {ε χ : ℝ≥0}
local notation "target(" u ")" => X.limitDigitFiltration a (P.chart u ∘ W)

theorem priced_fibre (interlaced : P.IsChain Interlaced a)
    {c : I → ℝ} {x : I → X} {u : 𝓞 F} {M : ℝ≥0}
    (loss : X.HasFullNorm a (P.chart u ∘ W) ε)
    (tests : ∀ i, IsPricedCondition P a W ε Λ χ (b i) (x i) (c i))
    (apart : Function.Injective b) (away : ∀ i, b i ≠ u) (one : 1 ≤ M)
    (cap : ∀ i : Option I, ‖(i.elim (.some u) b).elim 0 id‖₊ ≤ M) :
    let f := (hnFiltration (markedPointEmbedding apart) x).fibre (u : F)
    ∑ i, c i - P.orbitDegreeBound a -
      χ * (((Fintype.card I:ℝ)+1)^2 * Real.log (2*M) / 2 *
        ((∑ i, ‖x i‖^2) + (∑ i, ‖x i‖)^2 - pencilCorrection I (∑ i, ‖x i‖) ‖f‖)) ≤
      Real.sqrt (liftValue Λ χ target(u)) * ‖f‖ := by
  let f := (hnFiltration (markedPointEmbedding apart) x).fibre (u : F)
  have out := notMem_range_markedPointEmbedding apart away
  have low : ∑ i, c i + χ * ∑ i, H(x i) - P.orbitDegreeBound a ≤ ⟪target(u),X.reduce f⟫ := by
    rw [mul_sum,← sum_add_distrib]
    exact le_inner_reduce_fibre_hnFiltration (fun _ => rfl) out interlaced loss
      (fun i => (tests i).condition)
  have high := pencil_bound (Λ := Λ) (b := b) (fun _ => rfl) out one cap x
  have center (i) : IsCentered (x i) := (tests i).centered
  dsimp only
  rw [lift_value_eq,Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
  apply le_trans _ (inner_le_norm_mul_norm _ _)
  have value : ⟪target(u),X.reduce f⟫ - χ*H(f) ≤ ⟪cheapestLift Λ χ target(u),f⟫ :=
    isGradientOn_cheapestLift.le_inner f (isCentered_fibre_hnFiltration out).mem
  apply le_trans _ value
  unfold f at *
  linarith only [low,mul_le_mul_of_nonneg_left high χ.coe_nonneg]

end HeightGeometry.Rate
