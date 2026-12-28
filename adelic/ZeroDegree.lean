import TestBoundary
import ProjectionBound

/-!
# Projection at degree zero

A filtration of degree zero projects to a constant. The
constant need not agree with the values of the filtration at
the fixed rational points. In the example below the norm
strictly decreases.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter
open scoped RealInnerProductSpace OnePoint

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A}

/-- At degree zero the nearest constant is already the nearest
point of the entire closed cone. -/
theorem zero_projection (zero : Ω.DegreeLE 0) :
    let w := (isConeEmbedding_const A).nearest Ω
    IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) (const w) := by
  intro w
  refine ⟨constant_mem _,?_,?_⟩
  · intro H member
    refine response_comparison (hasFiniteDegree_const w) ?_ member
    refine (Eventually.of_forall ?_).frequently
    intro s u
    rw [degree_zero_local zero,localParabolicDegree_const,CatZeroCone.inner_comm u w]
    exact (isConeEmbedding_const A).inner_le_inner_nearest Ω u
  · rw [norm_const]
    exact ((isConeEmbedding_const A).inner_apply_nearest Ω).ge

/-- The only members of degree zero are the constants. -/
theorem degree_zero_iff (zero : Ω.DegreeLE 0) :
    Ω ∈ hnClosure A ↔ ∃ z : A, Ω = const z := by
  constructor
  · intro member
    have self : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) Ω :=
      ⟨member,fun _ _ => le_rfl,(inner_self _).ge⟩
    exact ⟨_,(zero_projection zero).unique self⟩
  rintro ⟨z,rfl⟩
  exact constant_mem _

/-- Two distinct filtrations can have the same fixed fibres and
the same projection. The fixed fibre has strictly larger norm
than the value of the projected constant. -/
theorem same_projection_loss (A : FiltrationCone F) :
    ∃ (Ω Ψ : LimitBundleFiltration A) (z w : A),
      Ω.DegreeLE 0 ∧ Ψ.DegreeLE 0 ∧ Ω ≠ Ψ ∧
      (∀ p, Ω.fibre p = z ∧ Ψ.fibre p = z) ∧ ‖w‖ < ‖z‖ ∧
      IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) (const w) ∧
      IsGradientOn (hnClosure A) (fun H => ⟪Ψ,H⟫) (const w) ∧
      ∀ p, localParabolicDegree p z Ω < ‖z‖^2 := by
  obtain ⟨Ω,Ψ,z,left,right,ne,_,out,_,values,_,_,all⟩ := invisible_pair A
  let w := (isConeEmbedding_const A).nearest Ω
  have first : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) (const w) := zero_projection left
  have second : IsGradientOn (hnClosure A) (fun H => ⟪Ψ,H⟫) (const w) := by
    refine ⟨first.mem,fun H mem => ?_,?_⟩
    · exact (all H mem).1.ge.trans (first.le_inner H mem)
    · exact first.norm_sq_le.trans (all _ first.mem).1.le
  have gap : 0 < dist Ω (const w) := dist_pos.mpr (fun eq => out (eq.symm ▸ first.mem))
  have size : ‖Ω‖ = ‖z‖ := (norm_fibre Ω ∞).symm.trans (congrArg _ (values ∞).1)
  have ds := dist_sq_eq Ω (const w)
  rw [show ⟪Ω,const w⟫ = ‖const w‖^2 from first.apply_self_eq_norm_sq,norm_const,size] at ds
  have loss : ‖w‖ < ‖z‖ := by
    nlinarith only [ds,sq_pos_of_pos gap,CatZeroCone.norm_nonneg w,CatZeroCone.norm_nonneg z]
  refine ⟨Ω,Ψ,z,w,left,right,ne,values,loss,first,second,?_⟩
  intro p
  rw [degree_zero_local left,sq]
  exact ((isConeEmbedding_const A).inner_le_inner_nearest Ω z).trans_lt
    ((inner_le_norm_mul_norm w z).trans_lt
      (mul_lt_mul_of_pos_right loss ((CatZeroCone.norm_nonneg w).trans_lt loss)))

end JetGeometry
