import PolynomialOrbit
import PublicPencil

/-!
# Translations of a fixed pencil

For a coefficient tuple (V,U), translation by s replaces it
by (V+sU,U). The resulting limit filtration is the pullback.
Congruent translations give identical reduced filtrations.
-/
noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP DigitProfile SpectralMeasure Matrix Filter
open scoped NNReal RealInnerProductSpace MatrixGroups

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {W : SampleSpace → κ ⊕ κ → 𝓞 F} {a c : κ → DigitProfile} {θ : DigitProfile}
  {Ω Ψ : LimitBundleFiltration A}

local notation "incl" => algebraMap (𝓞 F) F
local notation "shift" s:max => affineLine (incl s) 1 one_ne_zero

/-- The public linear jet curve is natural under translation by any integral parameter. -/
theorem translated_pencil (s : 𝓞 F) (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) (chain : ∀ k, Interlaced (a k) (c k))
    (curve : IsJetCurve a c W Ω) :
    IsJetCurve a c (taylorCoordsAt (.some s) ∘ W) (Ω.pullback (shift s)) := by
  classical
  let P := linearPolynomialCoords κ
  have flat := full.chart_comp (P := P) (.some s)
  obtain ⟨Ψ,h⟩ := (pencil flat support chain).1.exists
  have under : ∀ i, (Sum.elim a c i).IsSupportedIn θ :=
    Sum.rec support fun k => (support k).of_le (chain k).le
  let M := (frame (.some s)).val
  let G := GeneralLinearGroup.mkOfDetNeZero !![(1:F), incl s;0,1]
    (by simp [Matrix.det_fin_two])
  have up : M.map incl = G.val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [G,M,val_frame]
  have mat : taylorCoordsAt (.some s) ∘ W = (fun o => W o ᵥ* P.formAction M) := by
    funext o
    exact P.chart_apply _ _
  have change : Ω.pullback (shift s) = Ψ := by
    have nz : M.det ≠ 0 := by simp [M,val_frame,Matrix.det_fin_two]
    have comp : Ψ.MeetsConditions
        (fun q y b => IsLocalDegreeCondition P (Sum.elim a c)
          (fun o => W o ᵥ* P.formAction M) q b y) (P.orbitDegreeBound (Sum.elim a c)) := by
      rw [← mat]
      exact h.toMeetsConditions
    exact projective_taylor nz G up full under (.linear chain) curve.toMeetsConditions
      comp curve.norm_eq.le h.norm_eq.le
  rw [change]
  exact h

variable (𝔭 : HeightOneSpectrum (𝓞 F))

/-- In the standard frame the full reduced filtrations agree. -/
theorem congruent_pulls {s t : 𝓞 F} (same : 𝔭.toResidue s = 𝔭.toResidue t)
    (finite : Ω.HasFiniteDegree) :
    𝔭.redBundleFiltration (Ω.pullback (shift s)) = 𝔭.redBundleFiltration (Ω.pullback (shift t)) := by
  let H (r : 𝔽̄_[𝔭.p]) := affineLine r 1 one_ne_zero
  have transport (r : 𝓞 F) : 𝔭.redBundleFiltration (Ω.pullback (shift r)) =
      (𝔭.redBundleFiltration Ω).pullback (H (𝔭.toResidue r)) := by
    let T : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![1,r;0,1]
    let G := GeneralLinearGroup.mkOfDetNeZero !![(1:F), incl r;0,1] (by simp [Matrix.det_fin_two])
    let J := GeneralLinearGroup.mkOfDetNeZero !![(1:𝔽̄_[𝔭.p]), 𝔭.toResidue r;0,1]
      (by simp [Matrix.det_fin_two])
    exact limit_transport 𝔭 T G J
      (by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [T,G])
      (by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [T,J]) finite
  rw [transport,transport,same]

end JetGeometry
