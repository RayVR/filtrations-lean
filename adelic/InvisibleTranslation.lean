import MovingValues

/-!
# Fixed points and local degree tests can all agree

For degree zero the local parabolic degree equals the pairing
with a constant. Translation preserves these pairings. The
example with a moving pair of adjacent points therefore has
the same answers after translation, for every fixed point and
every weight.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration MetricLatticeHom OnePoint
open CatZeroCone Filter
open scoped RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A}

/-- Degree zero leaves no space between the two local bounds. -/
theorem degree_zero_local (zero : Ω.DegreeLE 0) (s : OnePoint F) (u : A) :
    localParabolicDegree s u Ω = ⟪Ω,const u⟫ := by
  have bound := (degreeLE_iff.mp zero).1.localParabolicDegree_le s u
  refine le_antisymm (by linarith only [bound,zero.degree_le]) ?_
  grw [localParabolicDegree,← BusemannPairing.inner_le,one_mul]

/-- A projective coordinate change preserves pairings with
constants on the whole domain of finite degree. -/
theorem coordinate_pairing {φ ψ : RationalMap F} (inverse : ∀ᶠ s in cofinite, φ (ψ s) = s)
    (finite : Ω.HasFiniteDegree) (u : A) :
    ⟪Ω.pullback φ,const u⟫ = ⟪Ω,const u⟫ := by
  have mono (f : RationalMap F) (x : LimitBundleFiltration A) :
      ⟪x,const u⟫ ≤ ⟪x.pullback f,const u⟫ := by
    have h : IsNormPreservingContraction fun a : LimitBundleFiltration A => a.pullback f :=
      isNormPreservingContraction_mapUltralimit (Subbundle.pullback f)
    simpa only [pullback_const] using h.inner_le_inner_map x (const u)
  have back := mono ψ (Ω.pullback φ)
  rw [pullback_inverse φ ψ inverse finite] at back
  exact back.antisymm (mono φ Ω)

local notation "τ" => affineLine (1:F) 1 one_ne_zero

/-- Translation moves this filtration. Every fibre, the norm,
the degree and every local test remain unchanged. -/
theorem invisible_translation (A : FiltrationCone F) :
    ∃ (Ω : LimitBundleFiltration A) (z : A),
      let Ψ := Ω.pullback τ
      Ω.DegreeLE 0 ∧ Ψ.DegreeLE 0 ∧ Ω ≠ Ψ ∧ ‖Ω‖ = ‖Ψ‖ ∧
      (∀ p, Ω.fibre p = z ∧ Ψ.fibre p = z) ∧
      (∀ (p : OnePoint F) (u : A), localParabolicDegree p u Ω = localParabolicDegree p u Ψ) ∧
      ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (x : I → A),
        parabolicDegree ν x Ω = parabolicDegree ν x Ψ := by
  obtain ⟨Ω,z,zero,fixed,moves⟩ := degree_zero_motion A
  let Ψ := Ω.pullback τ
  have zero' : Ψ.DegreeLE 0 := by simpa [Ψ] using zero.pullback (τ)
  have back : ∀ᶠ s in cofinite, (τ) (affineLine (-1) 1 one_ne_zero s) = s := by
    refine Eventually.of_forall fun s => ?_
    cases s <;> simp [affine_infty]
  have same (p) (u : A) : localParabolicDegree p u Ω = localParabolicDegree p u Ψ := by
    rw [degree_zero_local zero,degree_zero_local zero']
    exact (coordinate_pairing back (degreeLE_iff.mp zero).1 u).symm
  refine ⟨Ω,z,zero,zero',dist_pos.mp moves,(norm_pullback ..).symm,?_,same,?_⟩
  · intro p
    exact ⟨fixed p,(fibre_pullback ..).trans (fixed _)⟩
  intro I _ ν x
  have d := zero.degree_le.antisymm (degree_nonneg _)
  have e := zero'.degree_le.antisymm (degree_nonneg _)
  change parabolicDegree ν x Ω = parabolicDegree ν x Ψ
  simp only [parabolicDegree,same,d,e]

end JetGeometry
