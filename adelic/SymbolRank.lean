import CodeSweep

/-!
# Logarithmic rank for a finite alphabet

The image on a union is a sum of subgroups. The image
on an intersection can be smaller than their intersection.
-/

noncomputable section
open Matrix MeasureTheory
namespace HeightGeometry.Cuts
open Tower
variable {O I J : Type} [CommRing O] [Fintype J] [DecidableEq J] (p : Matrix I J O)
local notation "H(" S ")" =>
  (AddMonoidHom.range (LinearMap.toAddMonoidHom (Matrix.toLin' (restrictColumns p S))))
local notation "card(" H ")" => ((Nat.card ↥H) : ℝ)
local notation "rank(" S ")" => (Real.log card(H(S)))

theorem range_inclusion {S T : Set J} (h : S ⊆ T) : H(S) ≤ H(T) := by
  classical
  rintro _ ⟨x,rfl⟩
  refine ⟨fun j => if j ∈ S then x j else 0,?_⟩
  change restrictColumns p T *ᵥ _ = restrictColumns p S *ᵥ x
  ext i
  simp only [mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j ∈ S
  · simp [restrictColumns,e,h e]
  simp [restrictColumns,e]

theorem range_union (S T : Set J) : H((S ∪ T)) = H(S) ⊔ H(T) := by
  classical
  refine le_antisymm ?_ (sup_le (range_inclusion p Set.subset_union_left)
    (range_inclusion p Set.subset_union_right))
  rintro _ ⟨x,rfl⟩
  let y := (restrictColumns p S) *ᵥ x
  let z := (restrictColumns p T) *ᵥ (fun j => if j ∈ S then 0 else x j)
  have eq : (restrictColumns p (S ∪ T)) *ᵥ x = y + z := by
    ext i
    simp only [y,z,Pi.add_apply,mulVec,dotProduct,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j ∈ S
    · simp [restrictColumns,e]
    simp [restrictColumns,e]
  change (restrictColumns p (S ∪ T)) *ᵥ x ∈ _
  rw [eq]
  exact (H(S) ⊔ H(T)).add_mem ((show H(S) ≤ H(S) ⊔ H(T) from le_sup_left) (show y ∈ H(S) from ⟨_,rfl⟩))
    ((show H(T) ≤ H(S) ⊔ H(T) from le_sup_right) (show z ∈ H(T) from ⟨_,rfl⟩))

theorem log_subgroup {G : Type} [AddCommGroup G] [Finite G] (U V : AddSubgroup G) :
    Real.log card((U ⊔ V)) + Real.log card((U ⊓ V)) =
      Real.log card(U) + Real.log card(V) := by
  have e : Nat.card ↥(U ⊔ V) * Nat.card ↥(U ⊓ V) = Nat.card U * Nat.card V := by
    have h := U.relIndex_mul_card (U ⊔ V)
    rw [inf_eq_left.mpr le_sup_left,V.relIndex_sup_left U] at h
    rw [← h,← U.relIndex_mul_card V]
    ring
  have a (W : AddSubgroup G) : card(W) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← Real.log_mul (a _) (a _),← Real.log_mul (a _) (a _),← Nat.cast_mul,e,Nat.cast_mul]

variable [Fintype I] [Finite O]

theorem rank_submodular (S T : Set J) :
    rank((S ∪ T)) + rank((S ∩ T)) ≤ rank(S) + rank(T) := by
  rw [range_union,← log_subgroup H(S) H(T)]
  apply add_le_add_right
  have h : H((S ∩ T)) ≤ H(S) ⊓ H(T) :=
    le_inf (range_inclusion p Set.inter_subset_left) (range_inclusion p Set.inter_subset_right)
  exact Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (AddSubgroup.card_le_of_le h))

end HeightGeometry.Cuts
