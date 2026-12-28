import MaskImages

/-!
# Propagation of a direct sum to all definable subspaces

For two disjoint summands, add the dimensions of the two
intersections in each power. This sum cannot exceed the original
dimension. The modular identity for a matrix forces equality
to persist under images with sums and preimages with intersections.
-/

noncomputable section
open NumberField RankModule ValuedModule Matrix
  MetricLattice ValuedLattice CompleteMetricLattice
  Filter Topology Set
namespace HeightGeometry.Frame
variable {K : Type} [CommRing K] {M : RankModule K}
  {I J : Type} [Fintype I] [Fintype J]
  {X Y : M.Sub Unit} (away : X ⊓ Y = ⊥) (cover : X ⊔ Y = ⊤)
  (U : M.Sub I) (V : M.Sub J) (p : Matrix J I K)
local notation "part(" U "," X ")" => (U ⊓ ValuedModule.Sub.pow X _)
local notation "total(" U ")" => (dim part(U,X) + dim part(U,Y))

include away in
theorem split_sum :
    total(U) = dim (part(U,X) ⊔ part(U,Y)) := by
  have le : part(U,X) ⊓ part(U,Y) ≤ X.pow I ⊓ Y.pow I := inf_le_inf inf_le_right inf_le_right
  rw [Tower.pow_inf,away,Sub.bot_pow,le_bot_iff] at le
  have e := val_sup_add_val_inf part(U,X) part(U,Y)
  rw [le,val_bot,add_zero] at e
  exact e.symm

include away in
theorem split_bound : total(U) ≤ dim U := by
  rw [split_sum away]
  exact val_mono (sup_le inf_le_left inf_le_left)

include away in
theorem split_iff :
    total(U) = dim U ↔ part(U,X) ⊔ part(U,Y) = U := by
  rw [split_sum away]
  exact ⟨fun e => eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) e.ge,fun e => by rw [e]⟩

theorem part_modular (Z : M.Sub Unit) :
    dim part(U,Z) + dim part(V,Z) ≤
      dim part((U.mapSup p V),Z) + dim part((U.infComap p V),Z) := by
  have l : (part(U,Z)).mapSup p part(V,Z) ≤ part((U.mapSup p V),Z) := by
    refine le_inf (Sub.mapSup_mono inf_le_left inf_le_left) ?_
    rw [Sub.mapSup_eq]
    exact sup_le ((Sub.map_mono _ inf_le_right).trans (Sub.map_pow_le p Z)) inf_le_right
  have r : (part(U,Z)).infComap p part(V,Z) ≤ part((U.infComap p V),Z) :=
    le_inf (Sub.infComap_mono inf_le_left inf_le_left)
      ((Sub.infComap_le_left ..).trans inf_le_right)
  exact (val_mapSup_add_val_infComap part(U,Z) p part(V,Z)).symm.le.trans
    (add_le_add (val_mono l) (val_mono r))

include away in
theorem split_modular (u : total(U) = dim U) (v : total(V) = dim V) :
    total((U.mapSup p V)) = dim (U.mapSup p V) ∧
    total((U.infComap p V)) = dim (U.infComap p V) := by
  have a := split_bound away (U.mapSup p V)
  have b := split_bound away (U.infComap p V)
  have e : dim (U.mapSup p V) + dim (U.infComap p V) = dim U + dim V :=
    val_mapSup_add_val_infComap U p V
  constructor
  · exact a.antisymm (by linarith only [e,b,u,v,part_modular U V p X,part_modular U V p Y])
  exact b.antisymm (by linarith only [e,a,u,v,part_modular U V p X,part_modular U V p Y])

include away cover in
theorem split_definable {s : Set (M.Sub Unit)}
    (gen : ∀ Z ∈ s, (Z ⊓ X) ⊔ (Z ⊓ Y) = Z) (definable : IsDefinableFrom s U) :
    part(U,X) ⊔ part(U,Y) = U := by
  apply (split_iff away U).mp
  induction definable with
  | of_mem h =>
    apply (split_iff away _).mpr
    rw [Sub.pow_unit,Sub.pow_unit]
    exact gen _ h
  | bot => simp [dim_bot]
  | @top J _ =>
    have k := val_sup_add_val_inf X Y
    rw [away,cover,val_bot,add_zero] at k
    have eq : dim X + dim Y = 1 := k.symm.trans (by simp)
    simp only [top_inf_eq,dim_pow,dim_top,← mul_add,eq,mul_one]
  | mapSup _ p _ u v => exact (split_modular away _ _ p u v).1
  | infComap _ p _ u v => exact (split_modular away _ _ p u v).2

end HeightGeometry.Frame
