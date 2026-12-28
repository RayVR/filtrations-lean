import SplitInterval

/-!
# The difference between two nested cuts

Take a smaller upper step inside a larger one. Its
complement intersects the larger step in a band. The
rank on the band is the difference of the two ranks.
-/

noncomputable section
open ValuedModule RankModule MetricLattice CompleteMetricLattice
namespace JetGeometry
variable {F : Type} [Field F] {M : RankModule F} {P Q S T : M.Sub Unit}
  (sep : IsCompl P Q)
local notation "parts(" S "," P "," Q ")" => (S ⊓ P ⊔ S ⊓ Q)
variable {A B : M.Sub Unit} (high : IsCompl A B) (inc : A ≤ P)
local notation "E" => (P ⊓ B)
local notation "G" => (Q ⊔ A)

include inc in
theorem band_slice (hs : S = parts(S,A,B)) : S ⊓ P = S ⊓ A ⊔ S ⊓ E := by
  calc S ⊓ P
    _ = (S ⊓ A ⊔ S ⊓ B) ⊓ P := congrArg (· ⊓ P) hs
    _ = _ := by rw [sup_inf_assoc_of_le _ (inf_le_right.trans inc : S ⊓ A ≤ P),
      inf_assoc,inf_comm B]

include sep high inc in
theorem band_compl : IsCompl E G := by
  have eq : G ⊓ P = A := by
    rw [sup_comm,sup_inf_assoc_of_le _ inc,sep.symm.inf_eq_bot,sup_bot_eq]
  constructor
  · rw [disjoint_iff,inf_comm,← inf_assoc,eq,high.inf_eq_bot]
  rw [codisjoint_iff_le_sup,← sep.sup_eq_top]
  refine sup_le ?_ (le_sup_of_le_right le_sup_left)
  have cut : P = A ⊔ E := by
    rw [inf_comm P,← sup_inf_assoc_of_le B inc,high.sup_eq_top,top_inf_eq]
  exact cut.le.trans (sup_le (le_sup_of_le_right le_sup_right) le_sup_left)

include inc in
theorem band_split (hs : S = parts(S,P,Q)) (ht : S = parts(S,A,B)) :
    S = parts(S,E,G) := by
  refine le_antisymm (hs.le.trans (sup_le ?_ ?_)) (sup_le inf_le_left inf_le_left)
  · rw [band_slice inc ht]
    exact sup_le (le_sup_of_le_right (inf_le_inf_left _ le_sup_right)) le_sup_left
  exact le_sup_of_le_right (inf_le_inf_left _ le_sup_left)

include high inc in
theorem band_rank (ht : S = parts(S,A,B)) : dim (S ⊓ E) = dim (S ⊓ P) - dim (S ⊓ A) := by
  have disj : Disjoint (S ⊓ A) (S ⊓ E) :=
    high.disjoint.mono inf_le_right (inf_le_right.trans inf_le_right)
  have eq := val_sup_add_val_inf (S ⊓ A) (S ⊓ E)
  rw [← band_slice inc ht,disj.eq_bot,val_bot,add_zero] at eq
  linarith only [eq]

theorem restricted_compl {C : M.Sub Unit} (h : IsCompl P Q) (g : IsCompl A C)
    (ha : A = parts(A,P,Q)) (hc : C = parts(C,P,Q)) :
    IsCompl (A ⊓ P ⊔ Q) (C ⊓ P) := by
  have join := split_join h ha hc
  rw [g.sup_eq_top,top_inf_eq] at join
  constructor
  · rw [disjoint_iff]
    have cut : (A ⊓ P ⊔ Q) ⊓ P = A ⊓ P := by
      rw [sup_inf_assoc_of_le _ (show A ⊓ P ≤ P from inf_le_right),h.symm.inf_eq_bot,sup_bot_eq]
    rw [inf_comm C,← inf_assoc,cut,inf_right_comm,g.inf_eq_bot,bot_inf_eq]
  rw [codisjoint_iff,sup_right_comm,← join,h.sup_eq_top]

end JetGeometry
