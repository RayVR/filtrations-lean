import GenerateRows

/-!
# Finite sets of coefficients

The integral basis and one suffice over a number field.
Over the rationals one suffices alone.
-/

noncomputable section
open NumberField
namespace HeightGeometry.Tower

theorem finite_coefficients (F : Type) [Field F] [NumberField F] :
    ∃ s : Set (𝓞 F), s.Finite ∧ 1 ∈ s ∧ AddSubgroup.closure s = ⊤ := by
  let b := RingOfIntegers.basis F
  let : Finite (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) := Module.Finite.finite_basis b
  refine ⟨insert 1 (Set.range b),(Set.finite_range b).insert _,Set.mem_insert _ _,?_⟩
  apply top_unique
  have sub := AddSubgroup.closure_mono (Set.subset_insert 1 (Set.range b))
  rw [← Submodule.span_int_eq_addSubgroupClosure,b.span_eq] at sub
  exact sub

theorem one_generates : AddSubgroup.closure ({1} : Set (𝓞 ℚ)) = ⊤ := by
  let e := RingOfIntegers.equiv (K := ℚ) ℤ
  apply top_unique
  intro x _
  have h : e x • (1 : 𝓞 ℚ) = x := by
    apply e.injective
    simp
  rw [← h]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_singleton _)) _

end HeightGeometry.Tower
