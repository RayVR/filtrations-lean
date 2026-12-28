import HNProduct
import ProjectionBound

/-!
# The two projections and the closed cone of marked filtrations

The cone contains both coordinates of each member. Projection
onto the cone commutes with both coordinate projections, including
on inputs with no finite degree bound.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A}

theorem boundedPart_member (mem : Ω ∈ hnClosure A) : boundedPart Ω ∈ hnClosure A := by
  refine (adelic_subcone A).isClosed.closure_subset
    (map_mem_closure (f := boundedPart) continuous_boundedPart mem ?_)
  rintro _ ⟨I,fin,ν,z,r,rfl⟩
  rw [boundedPart_smul,boundedPart_hn]
  exact subset_closure ⟨I,fin,ν,_,r,rfl⟩

theorem singularPart_member (mem : Ω ∈ hnClosure A) : singularPart Ω ∈ hnClosure A := by
  refine (adelic_subcone A).isClosed.closure_subset
    (map_mem_closure (f := singularPart) continuous_singularPart mem ?_)
  rintro _ ⟨I,fin,ν,z,r,rfl⟩
  rw [singularPart_smul,singularPart_hn]
  exact subset_closure ⟨I,fin,ν,_,r,rfl⟩

theorem parts_member :
    Ω ∈ hnClosure A ↔ boundedPart Ω ∈ hnClosure A ∧ singularPart Ω ∈ hnClosure A := by
  refine ⟨fun mem => ⟨boundedPart_member mem,singularPart_member mem⟩,fun ⟨l,r⟩ => ?_⟩
  exact (parts_sum Ω).symm ▸ (adelic_subcone A).coneAdd_mem _ l _ r

/-- Project the two coordinates independently. -/
theorem parts_projection (h : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P) :
    IsGradientOn (hnClosure A) (fun H => ⟪boundedPart Ω,H⟫) (boundedPart P) ∧
    IsGradientOn (hnClosure A) (fun H => ⟪singularPart Ω,H⟫) (singularPart P) := by
  have l := boundedPart_member h.mem
  have r := singularPart_member h.mem
  have one (H : LimitBundleFiltration A) (m : H ∈ hnClosure A) :
      ⟪boundedPart Ω,H⟫ ≤ ⟪boundedPart P,H⟫ := by
    rw [← boundedPart_adjoint,← boundedPart_adjoint]
    exact h.le_inner _ (boundedPart_member m)
  have two (H : LimitBundleFiltration A) (m : H ∈ hnClosure A) :
      ⟪singularPart Ω,H⟫ ≤ ⟪singularPart P,H⟫ := by
    rw [← singularPart_adjoint,← singularPart_adjoint]
    exact h.le_inner _ (singularPart_member m)
  have a := one _ l
  have b := two _ r
  rw [inner_self] at a b
  have key : ‖P‖^2 ≤ ⟪Ω,P⟫ := h.norm_sq_le
  rw [parts_norm P,parts_pair Ω P] at key
  exact ⟨⟨l,one,by linarith only [key,b]⟩,⟨r,two,by linarith only [key,a]⟩⟩

end JetGeometry
