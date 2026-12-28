import PencilSpace

/-!
# The rank of a member of the pencil

A primitive column has a second column with determinant one.
This gives the upper rank bound in the same interval. The
lower bound uses the fixed intersection and the projection.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix MetricLattice CompleteMetricLattice
namespace JetGeometry
local notation "J" => (Unit ⊕ Unit ⊕ Unit)
variable {F : Type} [Field F] {M : RankModule F} {A C D : M.Sub Unit}
  (h : IsCompl A D) (g : IsCompl A C)
local notation "W" => (C ⊔ D)
local notation "H" => (A ⊓ W)
local notation "I" => (C ⊓ D)
local notation "B" => (pencilSource A C D)
local notation "R" => (splitRelation A C D)
local notation "Y" => (pencilSpace A C D)

include h g in
theorem pencil_dimensions :
    dim H + dim I = dim C ∧ dim H + dim C = dim W := by
  have a := val_sup_add_val_inf A C
  have b := val_sup_add_val_inf A D
  have c := val_sup_add_val_inf A W
  have d := val_sup_add_val_inf C D
  rw [g.sup_eq_top,g.inf_eq_bot,show val (⊥ : M.Sub Unit) = 0 from dim_bot] at a
  rw [h.sup_eq_top,h.inf_eq_bot,show val (⊥ : M.Sub Unit) = 0 from dim_bot] at b
  rw [← sup_assoc,g.sup_eq_top,top_sup_eq] at c
  constructor <;> linarith only [a,b,c,d]

include h g in
theorem pencil_relation_bound : dim R ≤ dim W := by
  rw [← splitRelation_injective h g (le_refl R)]
  apply dim_mono
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Sub.mem_map.mp hy
  obtain ⟨⟨_,a⟩,⟨_,d⟩,_⟩ := splitRelation_mem.mp hx
  rw [sumRow_apply]
  exact add_mem a ((le_sup_right : D ≤ W) d)

variable {p q u s : F}

include h g in
theorem pencil_rank (primitive : IsCoprime p q) : dim (Y p q) = dim C := by
  have rk : dim (Y p q) = dim ((B).map (pencilLift p q)) := by
    rw [← splitRelation_injective h g (pencil_lift_le p q),Sub.map_map,sum_pencilLift]
    rfl
  rw [rk]
  obtain ⟨lo,hi⟩ := pencil_dimensions h g
  apply le_antisymm
  · obtain ⟨a,b,unit⟩ := primitive
    have det : b*q - (-a)*p = 1 := by rw [neg_mul,sub_neg_eq_add,add_comm,unit]
    have top := pencil_second_column B b (-a) p q (pencil_lift_le b (-a))
      (pencil_lift_le p q)
    rw [det,one_smul,Sub.map_one,pencil_projection] at top
    linarith only [hi,top,pencil_relation_bound h g]
  have below := pencil_first_column I (splitLift A D C) primitive
  change dim ((B).map (secondRow F)) + dim I ≤ _ at below
  rw [pencil_projection,lo] at below
  exact below

include h g in
theorem pencil_distinct (left : IsCoprime p q) (right : IsCoprime u s)
    (det : p*s-q*u ≠ 0) :
    Y p q ⊔ Y u s = W ∧ Y p q ⊓ Y u s = I := by
  let V := (B).map (pencilLift p q) ⊔ (B).map (pencilLift u s)
  have sub : V ≤ R := sup_le (pencil_lift_le _ _) (pencil_lift_le _ _)
  have out : V.map (sumRow F) = Y p q ⊔ Y u s := by
    unfold V pencilSpace
    rw [(Sub.gc_map_comap _).l_sup,Sub.map_map,Sub.map_map,sum_pencilLift,sum_pencilLift]
  have l := pencil_rank h g left
  have r := pencil_rank h g right
  have one := pencil_interval (A := A) (C := C) (D := D) p q
  have two := pencil_interval (A := A) (C := C) (D := D) u s
  obtain ⟨lo,hi⟩ := pencil_dimensions h g
  have rank := pencil_second_column B p q u s (show (B).map (pencilLift p q) ≤ V from le_sup_left)
    le_sup_right
  rw [Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr det),Sub.map_one,pencil_projection,
    ← splitRelation_injective h g (pencil_lift_le u s),Sub.map_map,sum_pencilLift,
    ← splitRelation_injective h g sub,out] at rank
  change dim H + dim (Y u s) ≤ _ at rank
  have sup : Y p q ⊔ Y u s = W :=
    eq_of_le_of_val_le (sup_le one.2 two.2) (by linarith only [hi,r,rank])
  have val := val_sup_add_val_inf (Y p q) (Y u s)
  rw [sup] at val
  exact ⟨sup,(eq_of_le_of_val_le (le_inf one.1 two.1)
    (by linarith only [lo,hi,l,r,val])).symm⟩

end JetGeometry
