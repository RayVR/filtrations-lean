import IndependentSplit

/-!
# Splits and the lattice operations

A subspace is a sum of its two parts if doubling the
first coordinate preserves it. On subspaces with these
decompositions the component maps preserve joins.
-/

noncomputable section
open ValuedModule RankModule MetricLattice CompleteMetricLattice
namespace JetGeometry
variable {F : Type} [Field F] {M : RankModule F} {P Q S T : M.Sub Unit}
  (sep : IsCompl P Q)
local notation "parts(" S "," P "," Q ")" => (S ⊓ P ⊔ S ⊓ Q)

include sep in
theorem split_of_double [CharZero F]
    (fix : (splitScale sep 2 (by norm_num)).app S = S) : S = parts(S,P,Q) := by
  refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
  have all : x ∈ P ⊔ Q := by rw [sep.sup_eq_top]; simp
  obtain ⟨p,hp,q,hq,rfl⟩ := Sub.mem_sup.mp all
  have double : (2:F) • p + q ∈ S := by
    rw [← fix]
    exact (splitScale_mem sep _).mpr ⟨p,hp,q,hq,hx,rfl⟩
  have first : p ∈ S := by
    rw [two_smul] at double
    simpa only [add_sub_add_right_eq_sub,add_sub_cancel_right] using sub_mem double hx
  exact Sub.mem_sup.mpr ⟨p,Sub.mem_inf.mpr ⟨first,hp⟩,q,Sub.mem_inf.mpr
    ⟨by simpa using! sub_mem hx first,hq⟩,rfl⟩

include sep in
theorem split_projection (hs : S = parts(S,P,Q)) :
    (P ⊔ S) ⊓ Q = S ⊓ Q := by
  have eq : P ⊔ S = P ⊔ S ⊓ Q := by
    calc P ⊔ S
      _ = P ⊔ (S ⊓ P ⊔ S ⊓ Q) := congrArg (P ⊔ ·) hs
      _ = _ := by rw [← sup_assoc,sup_eq_left.mpr (show S ⊓ P ≤ P from inf_le_right)]
  rw [eq,sup_comm,sup_inf_assoc_of_le _ (show S ⊓ Q ≤ Q from inf_le_right),
    sep.inf_eq_bot,sup_bot_eq]

include sep in
theorem split_modular (hs : S = parts(S,P,Q)) (ht : T = parts(T,P,Q)) :
    S ⊓ (P ⊔ T) = S ⊓ P ⊔ S ⊓ T := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  calc S ⊓ (P ⊔ T)
    _ = (S ⊓ P ⊔ S ⊓ Q) ⊓ (P ⊔ T) := congrArg (· ⊓ (P ⊔ T)) hs
    _ = S ⊓ P ⊔ S ⊓ (T ⊓ Q) := by
      rw [sup_inf_assoc_of_le _ (show S ⊓ P ≤ P ⊔ T from inf_le_right.trans le_sup_left),
        inf_assoc,inf_comm Q,split_projection sep ht]
    _ ≤ _ := sup_le_sup le_rfl (inf_le_inf_left _ inf_le_left)

include sep in
theorem split_join (hs : S = parts(S,P,Q)) (ht : T = parts(T,P,Q)) :
    (S ⊔ T) ⊓ P = S ⊓ P ⊔ T ⊓ P := by
  let W := S ⊓ P ⊔ T ⊓ P
  have sub : S ⊔ T ≤ W ⊔ Q := by
    apply sup_le
    · exact hs.le.trans (sup_le_sup le_sup_left inf_le_right)
    exact ht.le.trans (sup_le_sup le_sup_right inf_le_right)
  have law : (W ⊔ Q) ⊓ P = W := by
    rw [sup_inf_assoc_of_le _ (show W ≤ P from sup_le inf_le_right inf_le_right),
      sep.symm.inf_eq_bot,sup_bot_eq]
  exact le_antisymm ((inf_le_inf_right _ sub).trans law.le)
    (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))

include sep in
theorem split_rank (hs : S = parts(S,P,Q)) : dim S = dim (S ⊓ P) + dim (S ⊓ Q) := by
  have disj := sep.disjoint.mono (show S ⊓ P ≤ P from inf_le_right)
    (show S ⊓ Q ≤ Q from inf_le_right)
  have v := val_sup_add_val_inf (S ⊓ P) (S ⊓ Q)
  rw [← hs,disj.eq_bot,val_bot,add_zero] at v
  exact v

end JetGeometry
