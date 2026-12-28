import TaylorRay

/-!
# Taylor interpolation at arbitrary integral target points

These statements use the integral embeddings of FullNorm.Interpolation.
The target need not avoid the marked points. Each finite weight may
have a separate scalar as long as the scaled profile has small gaps.
-/

noncomputable section
open NumberField ParabolicBundle FiltrationCone CatZeroCone
open Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ I : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  [Fintype κ] [Fintype I] {P : PolynomialCoords κ} {a C : κ → DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {u : A} {v : 𝓞 F} {p : I → 𝓞 F}
  {ν : Option I ↪ OnePoint F} {w : I → ℝ≥0}

/-- Interpolation with an arbitrary compensating point at infinity. -/
theorem marked_interpolation (full : ∀ z : 𝓞 F, A.HasFullNorm a (P.chart z ∘ W))
    (chain : P.IsChain Interlaced a) (small : ∀ i, P.HasSmallGaps (w i • a))
    (bal : P.IsDegreeBalancedBy a C) (finite : IsCompactlySupported C)
    (absorbs : A.AbsorbsTranslation C W (A.reduce u))
    (le : ⟪A.digitPoint a (P.chart v ∘ W),u⟫ ≤ profileInner a C)
    (integral : ∀ i, ν i = (i.elim .infty (p ·) : OnePoint (𝓞 F)).map (algebraMap _ F)) :
    let ζ (z : 𝓞 F) := A.digitPoint a (P.chart z ∘ W)
    (hnFiltration ν (·.elim u fun i => w i • ζ (p i))).fibre (v : F) =
      u ∔ (∑ i, w i) • ζ v := by
  let s : ℕ ↪ 𝓞 F := ⟨Nat.cast,Nat.cast_injective⟩
  let q (i : Option I) : OnePoint (𝓞 F) := i.elim .infty (p ·)
  have rep (i) : ν i = (q i).map (algebraMap _ F) := integral i
  have inj : q.Injective := by
    intro i j h
    apply ν.injective
    rw [rep,rep,h]
  have eq : ν = markedPointEmbedding inj := Function.Embedding.ext rep
  have many (j) := full (s j)
  obtain ⟨Ω,⟨meets,short⟩,_⟩ := unique_curve (s := s) many chain
  rw [eq]
  exact (weighted_taylor (p := p) (s := s) many chain meets short bal finite absorbs
    (full v) le inj (fun i => full (p i)) small).2

/-- Under a common full-norm profile the result is the digit point
for the sum of the balancing profile and all the finite profiles. -/
theorem marked_digit_point {γ : DigitProfile}
    (full : A.HasFullNorm (fun _ => γ) W) (le : ∀ k, a k ≤ γ) (cle : ∀ k, C k ≤ γ)
    (chain : P.IsChain Interlaced a) (small : ∀ i, P.HasSmallGaps (w i • a))
    (bal : P.IsDegreeBalancedBy a C)
    (integral : ∀ i, ν i = (i.elim .infty (p ·) : OnePoint (𝓞 F)).map (algebraMap _ F)) :
    (hnFiltration ν (·.elim (A.digitPoint C W) fun i =>
      w i • A.digitPoint a (P.chart (p i) ∘ W))).fibre (v : F) =
        A.digitPoint (C + (∑ i, w i) • a) (P.chart v ∘ W) := by
  let m := ∑ i, w i
  have samples (z : 𝓞 F) : A.HasFullNorm a (P.chart z ∘ W) :=
    (full.chart_comp _).of_le le
  have pole : A.HasFullNorm C W := full.of_le cle
  have move : A.digitPoint C (P.chart v ∘ W) = A.digitPoint C W :=
    A.digitPoint_linearMap full.dependsOnFinite
      (P.chart (.some v)).isUnit_det'.ne_zero (P.le_of_chart_ne_zero v bal.rises)
  have price : ⟪A.digitPoint a (P.chart v ∘ W),A.digitPoint C W⟫ = profileInner a C :=
    move ▸ (full.chart_comp _).inner_digitPoint_of_le le cle
  have total (k) : C k + m • a k ≤ (1+m) • γ := by grw [cle,le,add_smul,one_smul]
  have sum : A.HasFullNorm (C + m • a) (P.chart v ∘ W) :=
    (full.chart_comp _).of_le_smul total
  have value := marked_interpolation samples chain small bal pole.isCompactlySupported
    pole.absorbsTranslation price.le integral
  simpa only [sum.digitPoint_add,A.digitPoint_smul,move,m] using value

end JetGeometry
