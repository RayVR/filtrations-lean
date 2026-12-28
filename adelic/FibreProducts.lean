import PolynomialCurve

/-!
# The inner products of the fibres

On a polynomial family with a common full-norm profile,
a pair of fibres has one of just two inner products. The
formula is the same for every choice of coefficients.
-/

noncomputable section
open NumberField FiltrationCone ParabolicBundle LimitBundleFiltration CatZeroCone
open ModP SpectralMeasure DigitProfile Discrete
open scoped RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a b : κ → DigitProfile} {θ : DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {Ω Ψ : LimitBundleFiltration A}

local notation "At" X:max u:max => LimitBundleFiltration.fibre X (OnePoint.map (algebraMap (𝓞 F) F) u)

/-- For distinct points, reverse the order of the second set
of weights in each polynomial. At the same point use the
given order. -/
theorem fibre_products (full : A.HasFullNorm (fun _ => θ) W)
    (inside : ∀ k, (a k).IsSupportedIn θ) (inside' : ∀ k, (b k).IsSupportedIn θ)
    (left : P.IsChain Interlaced a) (right : P.IsChain Interlaced b)
    (fibres : ∀ s : OnePoint (𝓞 F), At Ω s = A.digitPoint a (P.chart s ∘ W))
    (fibres' : ∀ t : OnePoint (𝓞 F), At Ψ t = A.digitPoint b (P.chart t ∘ W))
    (s t : OnePoint (𝓞 F)) [Decidable (s = t)] :
    ⟪At Ω s,At Ψ t⟫ = if s = t then profileInner a b else profileInner a (b ∘ P.rev) := by
  obtain ⟨r,le⟩ := exists_le_smul_of_isSupportedIn inside
  obtain ⟨u,le'⟩ := exists_le_smul_of_isSupportedIn inside'
  have ma (k) : a k ≤ (r+u) • θ :=
    (le k).trans (smul_le_smul_of_nonneg_right (show r ≤ r + u from le_self_add) (zero_le : 0 ≤ θ))
  have mb (k) : b k ≤ (r+u) • θ :=
    (le' k).trans (smul_le_smul_of_nonneg_right (show u ≤ r + u from le_add_self) (zero_le : 0 ≤ θ))
  have large : A.HasFullNorm (fun _ => (r+u) • θ) W :=
    full.of_le_smul (c := r+u) fun _ => le_rfl
  rw [fibres,fibres']
  split
  next eq =>
    subst t
    exact (large.chart_comp _).inner_digitPoint_of_le ma mb
  next ne =>
    exact two_centre_inner large ma mb (fun i => (left i).le) (fun i => (right i).le) ne

/-- The values of a pencil with a weight on its first term only
are orthogonal at every two distinct centres, including infinity. -/
theorem orthogonal_pencil {W : SampleSpace → κ ⊕ κ → 𝓞 F}
    (full : A.HasFullNorm (fun _ => θ) W)
    (inside : ∀ k, (a k).IsSupportedIn θ)
    (curve : IsJetCurve a 0 W Ω) {s t : OnePoint (𝓞 F)} (ne : s ≠ t) :
    ⟪At Ω s,At Ω t⟫ = 0 := by
  classical
  let c := Sum.elim a (0 : κ → DigitProfile)
  have support : ∀ k, (c k).IsSupportedIn θ := Sum.rec inside fun _ => by simp [c,IsSupportedIn]
  have chain : (linearPolynomialCoords κ).IsChain Interlaced c := .linear curve.interlaced
  have deg := supported_degree full support chain curve.toMeetsConditions curve.norm_eq.le
  have fibres (v : OnePoint (𝓞 F)) : At Ω v = A.digitPoint c (taylorCoordsAt v ∘ W) :=
    all_fibres curve.toMeetsConditions curve.norm_eq.le deg (curve.full v)
  rw [fibre_products full support support chain chain fibres fibres,ite_eq_right ne]
  have swap : c ∘ (linearPolynomialCoords κ).rev = Sum.elim (0 : κ → DigitProfile) a := by
    funext i; cases i <;> rfl
  rw [swap]
  simp [c]

end JetGeometry
