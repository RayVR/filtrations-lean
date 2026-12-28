import HeightSphere

/-!
# A coupling of two uniform alphabets

Use the partitions of the same interval into m and n
equal parts. On the joint support, the sum of the two
indices determines the pair. There are at most m+n values.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Finset ModP ModP.EntropyCone CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace HeightGeometry.Entropy
variable {m n : ℕ} {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
  (X : Type*) [CatZeroCone X] [EntropyCone X]

private theorem balanced_row :
    IsBalanced (fun z : Fin (m*n) => z.divNat) := by
  have fst : IsBalanced (Prod.fst : Fin m × Fin n → Fin m) :=
    ⟨Fin n,Prod.snd,fun _ _ e => e,fun z => ⟨z,rfl⟩⟩
  exact fst.comp (IsBalanced.of_bijective finProdFinEquiv.symm.bijective)

theorem grid_coupling (m n : ℕ) :
    ∃ (a : Fin (m*n) → Fin m) (b : Fin (m*n) → Fin n),
      IsBalanced a ∧ IsBalanced b ∧ (univ.image (pair a b)).card ≤ m+n := by
  let a := fun z : Fin (m*n) => z.divNat
  let b := fun z : Fin (m*n) => ((finCongr (Nat.mul_comm m n)) z).divNat
  refine ⟨a,b,balanced_row,balanced_row.comp
    (IsBalanced.of_bijective (finCongr (Nat.mul_comm m n)).bijective),?_⟩
  let f := fun p : Fin m × Fin n => p.1.val + p.2.val
  have inc {z w : Fin (m*n)} (e : z ≤ w) (eq : f (pair a b z) = f (pair a b w)) :
      pair a b z = pair a b w := by
    have l : (a z).val ≤ (a w).val := Nat.div_le_div_right (show z.val ≤ w.val from e)
    have r : (b z).val ≤ (b w).val := Nat.div_le_div_right (show z.val ≤ w.val from e)
    change (a z).val + (b z).val = (a w).val + (b w).val at eq
    exact Prod.ext (Fin.ext (by omega : (a z).val = (a w).val))
      (Fin.ext (by omega : (b z).val = (b w).val))
  rw [← card_range (m+n)]
  refine card_le_card_of_injOn f (fun p _ => mem_range.mpr (Nat.add_lt_add p.1.isLt p.2.isLt)) ?_
  intro p hp q hq e
  obtain ⟨z,_,rfl⟩ := mem_image.mp hp
  obtain ⟨w,_,rfl⟩ := mem_image.mp hq
  exact (le_total z w).elim (fun l => inc l e) (fun l => (inc l e.symm).symm)

theorem alphabet_coupling (α β : Type) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ∃ (a : SampleSpace → α) (b : SampleSpace → β),
      Uniform a ∧ Uniform b ∧ DependsOnFinite (pair a b) ∧
        entropy (pair a b) ≤ Real.log (Fintype.card α + Fintype.card β : ℝ) := by
  classical
  let m := Fintype.card α
  let n := Fintype.card β
  have hm : 0 < m := Fintype.card_pos
  have hn : 0 < n := Fintype.card_pos
  let : NeZero (m*n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  obtain ⟨_,_,u,hu,_⟩ := exists_uniform_ker_eq_ker_pattern (Fin (m*n)) ∅
  obtain ⟨a,b,ha,hb,bd⟩ := grid_coupling m n
  let r := (Fintype.equivFin α).symm
  let s := (Fintype.equivFin β).symm
  let k := pair (r ∘ a) (s ∘ b)
  refine ⟨(r ∘ a) ∘ u,(s ∘ b) ∘ u,hu.comp ((IsBalanced.of_bijective r.bijective).comp ha),
    hu.comp ((IsBalanced.of_bijective s.bijective).comp hb),hu.dependsOnFinite.comp k,?_⟩
  change entropy (k ∘ u) ≤ Real.log ((m:ℝ)+n)
  rw [hu.entropy_comp,← Nat.cast_add]
  let t := (univ.image (pair a b)).image (Prod.map r s)
  have pos : 0 < (t.card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ((univ_nonempty.image _).image _))
  refine (entropy_le_log_card (X := k) univ_nonempty (t := t)
    (fun i hi => mem_image_of_mem _ (mem_image_of_mem _ hi))).trans ?_
  exact Real.log_le_log pos (Nat.cast_le.mpr (card_image_le.trans bd))

end HeightGeometry.Entropy
