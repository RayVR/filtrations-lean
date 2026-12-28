import IndexComposition

/-!
# Projection from a graph of two congruent rows

At depth n the second row imposes no new conditions.
The two projection indices on the graph therefore cost
at most the parts of the row indices beyond depth n.
-/

noncomputable section
open RankModule ValuedModule Matrix MetricLattice PlaceModule PlaceModule.IntegralStructure
namespace JetGeometry
variable {O F R : Type} [CommRing O] [Field F] [Algebra O F] [CommRing R] [Algebra O R]
  {M : RankModule F} {P : PlaceModule R} (L : P.IntegralStructure O M)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (W : M.Sub ι) {p q : Matrix Unit ι O} (n : ℕ)

theorem truncated_graph_eq
    (ker : W.infKer (p.mapAlgebraMap F) = ⊥)
    (same : q.mapAlgebraMap R - p.mapAlgebraMap R ∈ (P.ball 0 ι).hom (P.ball n Unit)) :
    L.truncatedIndex (p.fromRows q) W n = L.truncatedIndex p W n := by
  have both : W.infKer ((p.fromRows q).mapAlgebraMap F) = ⊥ := by
    rw [show (p.fromRows q).mapAlgebraMap F = (p.mapAlgebraMap F).fromRows (q.mapAlgebraMap F)
      from fromRows_map ..,Sub.infKer_fromRows,ker]
    exact le_bot_iff.mp (Sub.infComap_le_left ..)
  have ball : P.ball n (Unit ⊕ Unit) = (P.ball n Unit).directSum (P.ball n Unit) :=
    Sub.box_sum _
  have eq : (L.lattice W n).infComap ((p.fromRows q).mapAlgebraMap R) (P.ball n (Unit ⊕ Unit)) =
      (L.lattice W n).infComap (p.mapAlgebraMap R) (P.ball n Unit) := by
    rw [ball,show (p.fromRows q).mapAlgebraMap R = (p.mapAlgebraMap R).fromRows (q.mapAlgebraMap R)
      from fromRows_map ..,Sub.infComap_fromRows]
    refine le_antisymm (Sub.infComap_le_left ..) fun x hx => Sub.mem_infComap.mpr ⟨hx,?_⟩
    obtain ⟨mem,hp⟩ := Sub.mem_infComap.mp hx
    have diff := Sub.mem_hom.mp same x (((L.isRay W).mem_Icc n).2 mem)
    rw [map_sub,LinearMap.sub_apply] at diff
    simpa only [sub_add_cancel] using add_mem diff hp
  rw [L.truncatedIndex_eq_val_infComap_sub,L.truncatedIndex_eq_val_infComap_sub,ker,both,eq]

theorem graph_index_tail {J : Matrix (Unit ⊕ Unit) ι O} (u : Matrix Unit (Unit ⊕ Unit) O)
    (ker : (W.map (J.mapAlgebraMap F)).infKer (u.mapAlgebraMap F) = ⊥)
    (finite : L.HasFiniteIndex (u*J) W) :
    let V := W.map (J.mapAlgebraMap F)
    L.HasFiniteIndex u V ∧ L.index u V ≤ L.index (u*J) W - L.truncatedIndex J W n := by
  intro V
  apply row_index_le
  intro k
  have step := truncated_index_comp L J W u ker n k
  exact le_sub_iff_add_le'.mpr (step.trans (le_ciSup finite _))

end JetGeometry
