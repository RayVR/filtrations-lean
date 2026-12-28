import MaskImages

/-!
# Common outputs of two parts of a linear system

For a zero sum constraint, a partial sum can pass
through a cut precisely when the other side can
cancel it. Two different such sums require
different completions.
-/

noncomputable section
open Matrix Set
namespace HeightGeometry.Tower

theorem state_size {G : Type} [AddCommGroup G] (H K : AddSubgroup G)
    (h : H ⊔ K = ⊤) :
    Nat.card ↥(H ⊓ K) * Nat.card G = Nat.card H * Nat.card K := by
  have e := K.relIndex_sup_left H
  rw [h,AddSubgroup.relIndex_top_right] at e
  rw [← H.index_mul_card,e,← H.relIndex_mul_card K]
  ring

variable {O I J H : Type} [CommRing O] [Fintype J] [Fintype H]
  (p : Matrix I J O) (q : Matrix I H O)

theorem joint_size (span : ∀ z, ∃ x y, p *ᵥ x + q *ᵥ y = z) :
    Nat.card ↥(range p.mulVec ∩ range q.mulVec) * Nat.card (I → O) =
      imageCard p * imageCard q := by
  classical
  let P := (Matrix.toLin' p).toAddMonoidHom.range
  let Q := (Matrix.toLin' q).toAddMonoidHom.range
  have all : P ⊔ Q = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨x,y,rfl⟩ := span z
    have l : p *ᵥ x ∈ P := ⟨x,rfl⟩
    have r : q *ᵥ y ∈ Q := ⟨y,rfl⟩
    exact (P ⊔ Q).add_mem ((show P ≤ P ⊔ Q from le_sup_left) l)
      ((show Q ≤ P ⊔ Q from le_sup_right) r)
  exact state_size P Q all

open Classical in
theorem restriction_span {S T : Set J} (cover : ∀ j, j ∈ S ∨ j ∈ T)
    (onto : Function.Surjective p.mulVec) :
    ∀ z, ∃ x y, restrictColumns p S *ᵥ x + restrictColumns p T *ᵥ y = z := by
  intro z
  obtain ⟨x,rfl⟩ := onto z
  refine ⟨x,fun j => if j ∈ S then 0 else x j,?_⟩
  ext i
  simp only [Pi.add_apply,mulVec,dotProduct,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ S
  · simp [restrictColumns,h]
  simp [restrictColumns,h,(cover j).resolve_left h]

end HeightGeometry.Tower
