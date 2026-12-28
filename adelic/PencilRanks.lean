import PencilRows

/-!
# Rank estimates before and after reduction

The common vertical subspace contributes its full rank.
A primitive column retains the rank of the first coordinate
of the lifted complement. A second column adds at least
the rank that remains after multiplication by the determinant.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix MetricLattice CompleteMetricLattice
namespace JetGeometry
local notation "J" => (Unit ⊕ Unit ⊕ Unit)
variable {O : Type} [CommRing O] {N : RankModule O}

local notation "Id" => (1 : Matrix Unit Unit O)
variable {p q u s : O} {B : N.Sub J}

theorem pencil_cut_image (B : N.Sub J) (u s p q : O) :
    (B.map (pencilLift p q)).map (pencilCut u s) =
      (B.map (secondRow O)).map ((p*s-q*u) • Id) := by
  rw [Sub.map_map,cut_pencilLift,Sub.map_map]

theorem pencil_lift_inside {V : N.Sub J} (le : B.map (pencilLift u s) ≤ V) :
    B.map (pencilLift u s) ≤ V.infKer (pencilCut u s) := by
  intro x hx
  refine Sub.mem_infKer.mpr ⟨le hx,Sub.mem_bot.mp ?_⟩
  have zero : (B.map (pencilLift u s)).map (pencilCut u s) = ⊥ := by
    rw [pencil_cut_image,mul_comm u s,sub_self,zero_smul]
    simp
  rw [← zero]
  exact Sub.mem_map.mpr ⟨x,hx,rfl⟩

theorem pencil_second_column (B : N.Sub J) (p q u s : O) {V : N.Sub J}
    (left : B.map (pencilLift p q) ≤ V) (right : B.map (pencilLift u s) ≤ V) :
    dim ((B.map (secondRow O)).map ((p*s-q*u) • Id)) + dim (B.map (pencilLift u s)) ≤ dim V := by
  rw [← pencil_cut_image,← dim_map_add_dim_infKer (pencilCut u s) V]
  exact add_le_add (dim_mono (Sub.map_mono _ left)) (dim_mono (pencil_lift_inside right))

theorem pencil_first_column (I : N.Sub Unit) (S : N.Sub (Unit ⊕ Unit))
    (primitive : IsCoprime p q) :
    let B := I.directSum S
    dim (B.map (secondRow O)) + dim I ≤ dim (B.map (pencilLift p q)) := by
  intro T
  obtain ⟨s,u,one⟩ := primitive
  have eq : p*s - q*(-u) = 1 := by rw [mul_neg,sub_neg_eq_add,mul_comm p,mul_comm q,one]
  let V := T.map (pencilLift p q)
  let K := V.infKer (pencilCut (-u) s)
  have all : I ≤ K.map (sumRow O) := by
    intro i hi
    let z : J → N.Carrier := Sum.elim i 0
    have hz : z ∈ T := Sub.mem_directSum.mpr ⟨hi,zero_mem _⟩
    have mem : (pencilLift p q).onTuples z ∈ V := Sub.mem_map.mpr ⟨z,hz,rfl⟩
    refine Sub.mem_map.mpr ⟨_,Sub.mem_infKer.mpr ⟨mem,?_⟩,?_⟩
    · funext a
      simp [pencilLift_apply,pencilCut,firstRow,secondRow,onTuples_fromCols,z,Function.comp_def]
    funext a
    simp [pencilLift_apply,sumRow,onTuples_fromCols,z,Function.comp_def]
  have cap : dim I ≤ dim K := by
    apply (dim_mono all).trans
    rw [← dim_map_add_dim_infKer (sumRow O) K]
    exact le_add_of_nonneg_right (val_nonneg _)
  have rank := dim_map_add_dim_infKer (pencilCut (-u) s) V
  have img : V.map (pencilCut (-u) s) = T.map (secondRow O) := by
    unfold V
    rw [pencil_cut_image,eq,one_smul,Sub.map_one]
  rw [img] at rank
  exact (add_le_add le_rfl cap).trans_eq rank

end JetGeometry
