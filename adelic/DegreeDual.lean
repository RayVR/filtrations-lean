import DegreeApproximation
import ProjectionValue

/-!
# The additive constant is the degree

The same cone that admits reconstruction has an exact dual
description of its degree. It is enough to use marks in any
one infinite set. The converse assumes no degree bound.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A} {S : Set (OnePoint F)} {D : ℝ}

/-- The projection has finite degree at most that of the input.
This also applies to inputs outside the closed cone. -/
theorem projection_degree (finite : Ω.HasFiniteDegree)
    (nearest : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P) :
    P.DegreeLE Ω.degree := by
  refine (degree_from_tests (Set.infinite_univ (α := OnePoint F))
    (fun _ => projection_approached nearest) ?_).2
  intro I _ ν _ z
  have mem : hnFiltration ν z ∈ hnClosure A :=
    subset_closure ⟨I,inferInstance,ν,z,1,(one_smul ..).symm⟩
  have le := (parabolicDegree_le_inner_hnFiltration ν z finite).trans (nearest.le_inner _ mem)
  rwa [parabolicDegree,sub_le_iff_le_add'] at le

/-- A first order condition and a family of finite inequalities
are together necessary and sufficient. The inequalities only
use the prescribed infinite set. -/
theorem regular_degree_iff (many : S.Infinite) :
    Ω ∈ hnClosure A ∧ Ω.DegreeLE D ↔
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in cofinite, ∀ z : A, ‖z‖ ≤ δ →
        ⟪Ω.fibre s,z⟫ - localParabolicDegree s z Ω ≤ ε * ‖z‖) ∧
      ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F), (∀ i, ν i ∈ S) →
        ∀ z : I → A, (∑ i, localParabolicDegree (ν i) (z i) Ω) ≤
          D + ⟪Ω,hnFiltration ν z⟫ := by
  constructor
  · rintro ⟨member,degree⟩
    refine ⟨fun _ => first_order_contact member,?_⟩
    intro I _ ν _ z
    have le := parabolicDegree_le_inner_hnFiltration ν z (degreeLE_iff.mp degree).1
    rw [parabolicDegree,sub_le_iff_le_add'] at le
    exact le.trans (add_le_add_left degree.degree_le _)
  rintro ⟨contact,bound⟩
  refine degree_from_tests many (fun b below => ?_) bound
  obtain ⟨r,pos,hit⟩ := score_of_first_order contact below
  exact ⟨r,pos,hit.mono fun s hs t ht => ⟨_,hs t ht⟩⟩

/-- On the closed cone this characterizes a genuine degree
bound, even for an input of unknown degree. -/
theorem degree_iff_tests (member : Ω ∈ hnClosure A) (many : S.Infinite) :
    Ω.DegreeLE D ↔
      ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F), (∀ i, ν i ∈ S) →
        ∀ z : I → A, (∑ i, localParabolicDegree (ν i) (z i) Ω) ≤
          D + ⟪Ω,hnFiltration ν z⟫ :=
  ⟨fun h => ((regular_degree_iff many).mp ⟨member,h⟩).2,
    fun h => ((regular_degree_iff many).mpr ⟨fun _ => first_order_contact member,h⟩).2⟩

end JetGeometry
