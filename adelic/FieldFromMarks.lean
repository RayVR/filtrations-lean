import FieldCoordinates
import MarkedCrossRatio

/-!
# The field determined by four-point comparisons

Each field has its own cone and weights. The only relation
on points compares two ordered quadruples in the same field.
The numerical values need never be compared across fields.
-/

noncomputable section
open NumberField ParabolicBundle FiltrationCone OnePoint
open scoped Matrix

namespace JetGeometry

variable {F E : Type} [Field F] [Field E] [DecidableEq F] [DecidableEq E]
local notation "T" => Option (Fin 2)
local notation "Q" => (T ⊕ Unit)
variable [NumberField F] [NumberField E]

/-- Preservation of the relation in one direction suffices.
Both the test and its conclusion allow proper field extensions. -/
theorem field_from_marks (A : FiltrationCone F) (B : FiltrationCone E)
    (σ : OnePoint F ↪ OnePoint E) :
    (∀ ν μ : Q ↪ OnePoint F,
      (∀ z : Q → A, (∀ i, ∃ b, HeightLE (z i) b) →
        ‖hnFiltration ν z‖^2 = ‖hnFiltration μ z‖^2) →
      ∀ w : Q → B, (∀ i, ∃ b, HeightLE (w i) b) →
        ‖hnFiltration (ν.trans σ) w‖^2 = ‖hnFiltration (μ.trans σ) w‖^2) ↔
    ∃ (γ : GL (Fin 2) E) (φ : F →+* E), ∀ s, γ • σ s = OnePoint.map φ s := by
  constructor
  · intro preserve
    apply field_of_frames
    intro g k hn hz ho s
    obtain ⟨p,pn,pz,po⟩ := standard_frame F
    have base (i) : k • σ (p i) = σ (g • p i) := by
      cases i with
      | none => rwa [pn]
      | some i =>
        fin_cases i
        · exact pz.symm ▸ hz
        exact po.symm ▸ ho
    by_cases h : s ∈ Set.range p
    · obtain ⟨j,rfl⟩ := h
      exact base j
    let ν : Q ↪ OnePoint F := ⟨Sum.elim p fun _ => s,p.injective.sumElim
      (Function.injective_of_subsingleton _) fun i _ he => h ⟨i,he⟩⟩
    let μ : Q ↪ OnePoint F := ⟨fun i => g • ν i,(MulAction.injective g).comp ν.injective⟩
    exact fourth_image B (ν.trans σ) (μ.trans σ) k base
      (preserve ν μ ((four_marks A ν μ).mpr ⟨g,fun _ => rfl⟩)) (.inr ())
  rintro ⟨γ,φ,eq⟩ ν μ same
  obtain ⟨g,act⟩ := (four_marks A ν μ).mp same
  apply (four_marks B _ _).mpr
  refine ⟨γ⁻¹ * (g.map φ * γ),fun i => ?_⟩
  rw [Function.Embedding.trans_apply,Function.Embedding.trans_apply,
    mul_smul,inv_smul_eq_iff,mul_smul,eq,eq,← OnePoint.map_smul,act]

end JetGeometry
