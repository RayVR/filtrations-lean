import Lib.Polynomial.ProjectiveLine.RationalMap

/-!
# A rational function with prescribed simple poles

If S contains infinity, let D be the product of the linear
factors at the remaining points. Then X + 1/D has degree |S|.
Every fibre is finite and the poles are exactly S.
-/

noncomputable section
open Polynomial ParabolicBundle OnePoint Filter

namespace JetGeometry

variable {F : Type} [Field F]

/-- A map of the projective line with exactly the prescribed poles.
Each has multiplicity one since their number equals the degree. -/
theorem prescribed_poles (S : Finset (OnePoint F)) (inf : ∞ ∈ S) :
    ∃ φ : RationalMap F, φ.degree = S.card ∧ Tendsto φ cofinite cofinite ∧
      ∀ s : OnePoint F, φ s = ∞ ↔ s ∈ S := by
  classical
  let T : Finset F := S.preimage OnePoint.some OnePoint.coe_injective.injOn
  have mem (x : F) : x ∈ T ↔ (x : OnePoint F) ∈ S := Finset.mem_preimage
  have all : insert ∞ (T.image OnePoint.some) = S := by
    ext x
    cases x <;> simp [inf,mem]
  have count : S.card = T.card + 1 := by
    rw [← all,Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ OnePoint.coe_injective]
  let D : F[X] := ∏ x ∈ T, (X - C x)
  have nz : D ≠ 0 := (monic_prod_X_sub_C id T).ne_zero
  have roots (x : F) : D.eval x = 0 ↔ (x : OnePoint F) ∈ S := by
    simp [D,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,mem]
  let N : F[X] := X*D+1
  have deg : N.natDegree = D.natDegree+1 := by
    unfold N
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp [nz]),natDegree_X_mul nz]
  have cop (x : F) : N.eval x ≠ 0 ∨ D.eval x ≠ 0 := by
    by_cases h : D.eval x = 0
    · exact .inl (by simp [N,h])
    exact .inr h
  obtain ⟨φ,degree,pole,finite,_⟩ :=
    RationalMap.exists_of_eval_ne_zero cop (m := 1) one_pos deg.ge
  have top : φ ∞ = ∞ := RationalMap.apply_eq_of_le_multiplicity one_ne_zero pole
  have poles (s : OnePoint F) : φ s = ∞ ↔ s ∈ S := by
    cases s with
    | infty => simp [top,inf]
    | coe x =>
      rw [← roots]
      constructor
      · intro hx
        by_contra h
        have v := (finite x (N.eval x/D.eval x)).mpr (div_mul_cancel₀ _ h).symm
        simp [hx] at v
      intro h
      cases hx : φ x with
      | infty => rfl
      | coe y =>
        have eq := (finite x y).mp hx
        rw [h,mul_zero] at eq
        exact ((cop x).resolve_right (not_ne_iff.mpr h) eq).elim
  refine ⟨φ,by rw [degree,deg,count]; simp [D],?_,poles⟩
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro b
  cases b with
  | infty =>
    have same : φ ⁻¹' {∞} = (S : Set (OnePoint F)) := Set.ext poles
    rw [same]
    exact S.finite_toSet
  | coe y =>
    have lt : (y • D).natDegree < N.natDegree := (natDegree_smul_le _ _).trans_lt (by omega)
    have nonzero : N - y • D ≠ 0 := sub_ne_zero.mpr fun eq =>
      lt.ne (congrArg natDegree eq.symm)
    have bound := (finite_setOfPred_isRoot nonzero).image OnePoint.some
    apply Set.Finite.to_subtype
    refine bound.subset ?_
    intro s hs
    change φ s = (y : OnePoint F) at hs
    cases s with
    | infty => simp [top] at hs
    | coe x =>
      exact ⟨x,by simp only [Set.mem_ofPred_eq,IsRoot.def,eval_sub,eval_smul,smul_eq_mul,
        sub_eq_zero]; exact (finite x y).mp hs,rfl⟩

end JetGeometry
