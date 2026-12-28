import TwoCentres

/-!
# Inner products at two distinct points

For descending profiles, the inner product is the profile
inner product with the order of one profile reversed. This
holds for any two distinct centres, including infinity. In
particular, the size and prime factors of their difference
do not appear.
-/

noncomputable section
open NumberField ModP SpectralMeasure DigitProfile FiltrationCone ParabolicBundle
open CatZeroCone Discrete
open scoped RealInnerProductSpace

namespace JetGeometry

variable {κ : Type} [Fintype κ] {P : PolynomialCoords κ}
  {a b C : κ → DigitProfile}
  {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {W : SampleSpace → κ → 𝓞 F} {γ : DigitProfile}

/-- The two-centre formula for descending weights. -/
theorem two_centre_inner (full : A.HasFullNorm (fun _ => γ) W)
    (le : ∀ k, a k ≤ γ) (le' : ∀ k, b k ≤ γ)
    (left : P.IsChain (fun x y => y ≤ x) a)
    (right : P.IsChain (fun x y => y ≤ x) b)
    {s t : OnePoint (𝓞 F)} (ne : s ≠ t) :
    ⟪A.digitPoint a (P.chart s ∘ W),A.digitPoint b (P.chart t ∘ W)⟫ =
      profileInner a (b ∘ P.rev) := by
  obtain ⟨Z,ok,eq⟩ := common_chart (P := P) full ne
  rw [(eq a left).1,(eq b right).2,reverse_digits (P := P) ok.dependsOnFinite]
  exact ok.inner_digitPoint_of_le le (fun k => le' (P.rev k))

/-- The Taylor weights at one see the reversed pole with exactly
the same inner product as the Taylor weights at zero see the pole. -/
theorem opposite_pairing (full : A.HasFullNorm (fun _ => γ) W)
    (le : ∀ k, a k ≤ γ) (cle : ∀ k, C k ≤ γ) (chain : P.IsChain Interlaced a)
    (inc : P.IsChain (· ≤ ·) C) :
    ⟪A.digitPoint a (P.chart (.some (1 : 𝓞 F)) ∘ W),A.digitPoint C (P.chart .infty ∘ W)⟫ =
      profileInner a C := by
  have falls : P.IsChain (fun x y => y ≤ x) (C ∘ P.rev) := fun m => by
    simpa [Fin.rev_castSucc,Fin.rev_succ] using inc (m.1,m.2.rev)
  have ne : OnePoint.some (1 : 𝓞 F) ≠ OnePoint.some 0 := by simp
  have eq : P.chart (.some (0 : 𝓞 F)) ∘ W = W := by funext o; exact P.chart_zero _
  have h := two_centre_inner (P := P) (b := C ∘ P.rev) full le
    (fun k => cle (P.rev k)) (fun i => (chain i).le) falls ne
  rw [eq] at h
  rw [reverse_digits (P := P) full.dependsOnFinite]
  simpa [Function.comp_def] using h

end JetGeometry
