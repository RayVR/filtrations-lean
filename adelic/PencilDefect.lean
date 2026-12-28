import PencilDimension

/-!
# Two bounds for the loss of rank

The projections have fixed costs. For the sum of two
members of the pencil, the only variable term is the
loss of rank of the determinant on the horizontal space.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix MetricLattice CompleteMetricLattice
namespace JetGeometry
local notation "J" => (Unit ⊕ Unit ⊕ Unit)
variable {O : Type} [CommRing O] {N : RankModule O}

variable {I : N.Sub Unit} {S : N.Sub (Unit ⊕ Unit)} {T : N.Sub J} {H : N.Sub Unit}
  {p q u s : O}
local notation "B" => (I.directSum S)
local notation "P" => (secondRow O)
local notation "L" => (sumRow O)

theorem pencil_single_defect (primitive : IsCoprime p q)
    (inside : (B).map (pencilLift p q) ≤ T) :
    dim H + dim I - dim ((B).map (pencilRow p q)) ≤
      (dim H - dim ((B).map P)) + (dim T - dim (T.map L)) := by
  have defect := row_defect L inside
  rw [Sub.map_map,sum_pencilLift] at defect
  linarith only [defect,pencil_first_column I S primitive]

theorem pencil_double_defect (right : IsCoprime u s) (horizontal : (B).map P ≤ H)
    (left_in : (B).map (pencilLift p q) ≤ T) (right_in : (B).map (pencilLift u s) ≤ T) :
    dim H + (dim H + dim I) - dim ((B).map (pencilRow p q) ⊔ (B).map (pencilRow u s)) ≤
      2 * (dim H - dim ((B).map P)) + (dim T - dim (T.map L)) +
        (dim H - dim (H.map ((p*s-q*u) • (1 : Matrix Unit Unit O)))) := by
  let V := (B).map (pencilLift p q) ⊔ (B).map (pencilLift u s)
  have defect := row_defect L (show V ≤ T from sup_le left_in right_in)
  have out : V.map L = (B).map (pencilRow p q) ⊔ (B).map (pencilRow u s) := by
    unfold V
    rw [(Sub.gc_map_comap _).l_sup,Sub.map_map,Sub.map_map,sum_pencilLift,sum_pencilLift]
  rw [out] at defect
  have bound := pencil_second_column B p q u s
    (show (B).map (pencilLift p q) ≤ V from le_sup_left) le_sup_right
  have loss := row_defect ((p*s-q*u) • (1 : Matrix Unit Unit O)) horizontal
  linarith only [defect,bound,loss,pencil_first_column I S right]

end JetGeometry
