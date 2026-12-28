import JointTests

/-!
# Two alternative conditions at one point

If the admissible triples have only one centre, no numerical test
can use both alternatives there. Two distinct weights of the
same norm can force incompatible values in that fibre.
-/

noncomputable section
open NumberField FiltrationCone ParabolicBundle LimitBundleFiltration CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

private theorem one_weight {I : Type} [Fintype I] [Unique I]
    (q : I ↪ OnePoint F) (z : I → A) :
    hnFiltration q z = const (z default) := by
  have same : (fun i : I => (1 : ℝ≥0) • z default) = z := by
    funext i
    rw [one_smul,Subsingleton.elim i default]
  have h := hnFiltration_smul_eq_const_sum_smul q (fun _ => 1) (z default)
  rw [same] at h
  simpa using h

/-- An example where every finite numerical inequality holds
but there is no solution of the prescribed norm bound. -/
theorem lone_point {x y : A} (ne : x ≠ y) (equal : ‖x‖ = ‖y‖) (p : OnePoint (𝓞 F)) :
    let T (s : OnePoint (𝓞 F)) (z : A) (b : ℝ) := s = p ∧ (z = x ∨ z = y) ∧ b = ‖x‖^2
    jointBound T ‖x‖ 0 ∧
    ¬∃ Ω : LimitBundleFiltration A, Ω.MeetsConditions T 0 ∧ ‖Ω‖ ≤ ‖x‖ := by
  intro T
  constructor
  · intro I inst q z b ok inj
    cases isEmpty_or_nonempty I with
    | inl empty =>
      simpa using mul_nonneg (norm_nonneg x) (norm_nonneg (hnFiltration (markedPointEmbedding inj) z))
    | inr nonempty =>
      let i := Classical.choice nonempty
      have sub : Subsingleton I :=
        ⟨fun j k => inj ((ok j).1.trans (ok k).1.symm)⟩
      let : Unique I := ⟨⟨i⟩,fun _ => Subsingleton.elim _ i⟩
      have norm : ‖z default‖ = ‖x‖ := by
        rcases (ok default).2.1 with e | e
        · rw [e]
        rw [e,equal]
      rw [one_weight,norm_const,norm]
      simp [(ok default).2.2,pow_two]
  rintro ⟨Ω,h,short⟩
  have force {z : A} (member : z = x ∨ z = y) (norm : ‖z‖ = ‖x‖) : Ω = const z := by
    have test : T p z (‖x‖^2) := ⟨rfl,member,rfl⟩
    have lower := h.sum_sub_le (fun _ : Unit => test) (Function.injective_of_subsingleton _)
    apply eq_of_norm_le_of_sq_le_inner short (by rw [norm_const,norm])
    have upper := parabolicDegree_le_inner_hnFiltration
      (markedPointEmbedding (s := fun _ : Unit => p) (Function.injective_of_subsingleton _))
      (fun _ => z) h.finite
    rw [one_weight] at upper
    exact (show ‖x‖^2 ≤ _ by simpa using lower).trans upper
  have e := (force (.inl rfl) rfl).symm.trans (force (.inr rfl) equal.symm)
  exact ne (by simpa using congrArg (fun ω : LimitBundleFiltration A => ω.fibre (.infty : OnePoint F)) e)

end JetGeometry
