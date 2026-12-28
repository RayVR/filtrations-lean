import ResponsePairing
import InvisibleTranslation
import FibreDetermination

/-!
# The limit of determination by fixed local data

On the closed cone even one-sided comparison of local tests
on an infinite set implies comparison of every pairing. In
the ambient space two distinct points of degree zero can
have identical local data and identical distances to the
entire closed cone.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter
open scoped RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω Ψ : LimitBundleFiltration A}

/-- Equality of all local degree tests at infinitely many points
determines every pairing with a member of the closed cone. -/
theorem test_pairings (left : Ω.HasFiniteDegree) (right : Ψ.HasFiniteDegree)
    (often : ∃ᶠ s in cofinite, ∀ u : A, localParabolicDegree s u Ω = localParabolicDegree s u Ψ)
    {H : LimitBundleFiltration A} (member : H ∈ hnClosure A) : ⟪Ω,H⟫ = ⟪Ψ,H⟫ :=
  (response_comparison right (often.mono fun _ eq u => (eq u).le) member).antisymm
    (response_comparison left (often.mono fun _ eq u => (eq u).ge) member)

/-- On the closed cone one does not have to know the fibres or
the global degrees in order to distinguish finite-degree points. -/
theorem determined_by_tests (left : Ω.HasFiniteDegree) (right : Ψ.HasFiniteDegree)
    (often : ∃ᶠ s in cofinite, ∀ u : A, localParabolicDegree s u Ω = localParabolicDegree s u Ψ)
    (a : Ω ∈ hnClosure A) (b : Ψ ∈ hnClosure A) : Ω = Ψ := by
  have first := test_pairings left right often a
  have second := test_pairings left right often b
  rw [inner_self,CatZeroCone.inner_comm Ψ Ω] at first
  rw [inner_self] at second
  apply dist_eq_zero.mp
  nlinarith only [first,second,dist_sq_eq Ω Ψ]

/-- The sharp sampling threshold also holds for complete local
degree functions. Each test uses one point at a time. -/
theorem test_determination_iff (A : FiltrationCone F) {D : ℝ} (pos : 0 < D)
    (S : Set (OnePoint F)) :
    S.Infinite ↔
      ∀ Ω Ψ : LimitBundleFiltration A, Ω ∈ hnClosure A → Ψ ∈ hnClosure A →
        Ω.HasFiniteDegree → Ψ.HasFiniteDegree → Ω.degree = D → Ψ.degree = D →
        ‖Ω‖^2 = Real.log 2 → ‖Ψ‖^2 = Real.log 2 →
        (∀ s ∈ S, ∀ u : A, localParabolicDegree s u Ω = localParabolicDegree s u Ψ) →
          Ω = Ψ := by
  constructor
  · intro many Ω Ψ a b left right _ _ _ _ same
    exact determined_by_tests left right
      ((frequently_cofinite_iff_infinite.mpr many).mono same) a b
  intro separate small
  obtain ⟨Ω,Ψ,h,k,f,g,d,e,a,b,ne,_,eq,_⟩ := finite_indistinguishable A pos small
  exact ne (separate Ω Ψ h k f g d e a b eq)

/-- Every fixed observation agrees. No member of the closed
cone can tell the two apart by a distance measurement either. -/
theorem invisible_pair (A : FiltrationCone F) :
    ∃ (Ω Ψ : LimitBundleFiltration A) (z : A),
      Ω.DegreeLE 0 ∧ Ψ.DegreeLE 0 ∧ Ω ≠ Ψ ∧ ‖Ω‖ = ‖Ψ‖ ∧
      Ω ∉ hnClosure A ∧ Ψ ∉ hnClosure A ∧
      (∀ p, Ω.fibre p = z ∧ Ψ.fibre p = z) ∧
      (∀ (p : OnePoint F) (u : A), localParabolicDegree p u Ω = localParabolicDegree p u Ψ) ∧
      (∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (x : I → A),
        parabolicDegree ν x Ω = parabolicDegree ν x Ψ) ∧
      ∀ H ∈ hnClosure A, ⟪Ω,H⟫ = ⟪Ψ,H⟫ ∧ dist Ω H = dist Ψ H := by
  obtain ⟨Ω,z,left,right,ne,norm,values,localEq,tests⟩ := invisible_translation A
  let Ψ := Ω.pullback (affineLine 1 1 one_ne_zero)
  have all (H) (member : H ∈ hnClosure A) : ⟪Ω,H⟫ = ⟪Ψ,H⟫ ∧ dist Ω H = dist Ψ H := by
    have eq := test_pairings (degreeLE_iff.mp left).1 (degreeLE_iff.mp right).1
      (Eventually.of_forall localEq).frequently member
    refine ⟨eq,?_⟩
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,dist_sq_eq,dist_sq_eq,norm,eq]
  refine ⟨Ω,Ψ,z,left,right,ne,norm,?_,?_,values,localEq,tests,all⟩
  · intro member
    exact ne (dist_eq_zero.mp ((all Ω member).2.symm.trans (dist_self Ω))).symm
  intro member
  exact ne (dist_eq_zero.mp ((all Ψ member).2.trans (dist_self Ψ)))

end JetGeometry
