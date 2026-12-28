import RowSection

/-!
# Composition of local indices

Let p map a space to G. Assume that u is injective on G.
The defect of u p at depth n + k pays for the defect of
p at depth n and that of u at depth k. The two depths
can be chosen independently.
-/

noncomputable section
open RankModule ValuedModule Matrix MetricLattice PlaceModule PlaceModule.IntegralStructure
namespace JetGeometry
variable {O F R : Type} [CommRing O] [CommRing F] [Algebra O F] [CommRing R] [Algebra O R]
  {M : RankModule F} {P : PlaceModule R} (L : P.IntegralStructure O M)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

private theorem modular_gap {V : Type*} [Lattice V] [ValuedLattice V] {A X D : V}
    (le : A ≤ X) (high : A ≤ D) {E : V} (low : E ≤ D)
    {Y : V} (sub : Y ≤ X) :
    val (X ⊔ E) - val D ≤ val X - val (A ⊔ Y) + (val (Y ⊔ E) - val E) := by
  have first : val ((A ⊔ Y) ⊔ E) ≤ val (D ⊔ (Y ⊔ E)) :=
    val_mono (by rw [sup_assoc]; exact sup_le_sup_right high _)
  have second := val_mono (show E ≤ D ⊓ (Y ⊔ E) from le_inf low le_sup_right)
  have contained : A ⊔ Y ≤ X := sup_le le sub
  have fifth := val_mono (show (A ⊔ Y) ⊓ E ≤ X ⊓ E from inf_le_inf_right _ contained)
  linarith only [first,second,fifth,val_sup_add_val_inf X E,val_sup_add_val_inf (A ⊔ Y) E,
    val_sup_add_val_inf D (Y ⊔ E)]

private theorem mapped_gap {X A : P.Sub κ} (le : A ≤ X) (u : Matrix μ κ R) (C : P.Sub μ) :
    val (X.mapSup u C) - val (A.mapSup u C) = val X - val (A ⊔ X.infComap u C) := by
  have meet : A ⊓ X.infComap u C = A.infComap u C := by
    refine Sub.ext fun x => ?_
    simp only [Sub.mem_inf,Sub.mem_infComap]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,le h.1,h.2⟩⟩
  have mod := val_sup_add_val_inf A (X.infComap u C)
  rw [meet] at mod
  linarith only [mod,val_mapSup_add_val_infComap X u C,val_mapSup_add_val_infComap A u C]

theorem truncated_index_comp (p : Matrix κ ι O) (W : M.Sub ι) (u : Matrix μ κ O)
    (ker : (W.map (p.mapAlgebraMap F)).infKer (u.mapAlgebraMap F) = ⊥) (n k : ℕ) :
    L.truncatedIndex p W n + L.truncatedIndex u (W.map (p.mapAlgebraMap F)) k ≤
      L.truncatedIndex (u*p) W (n+k) := by
  let G := W.map (p.mapAlgebraMap F)
  let X := L.lattice G (n+k)
  let A := (L.lattice W (n+k)).mapSup (p.mapAlgebraMap R) (P.ball (n+k : ℕ) κ)
  let D := (L.lattice W n).mapSup (p.mapAlgebraMap R) (P.ball n κ)
  let C := P.ball (n+k : ℕ) μ
  let E := P.ball n κ
  let Y := X.infComap (u.mapAlgebraMap R) C
  have le : A ≤ X := L.mapSup_lattice_le p W _
  have lt (S : M.Sub ι) : L.lattice S (n+k) ≤ L.lattice S n :=
    le_sup_left.trans_eq ((L.isRay S).sup_ball le_self_add)
  have low : E ≤ D := (Sub.mapSup_le_iff.mp le_rfl).2
  have high : A ≤ D := Sub.mapSup_mono (lt W)
    (show P.ball (n+k : ℕ) κ ≤ E from le_sup_left.trans_eq (isRay_ball.sup_ball le_self_add))
  have split : L.truncatedIndex (u*p) W (n+k) - L.truncatedIndex u G (n+k) =
      val X - val (A ⊔ Y) := by
    rw [← mapped_gap le (u.mapAlgebraMap R) C]
    unfold A X G C
    simp only [truncatedIndex,Sub.map_map,Matrix.map_mul,
      ← Sub.mapSup_mapSup (mem_hom_of_le_ball (φ := (n+k : ℕ)) le_rfl le_rfl _)]
    ring
  have tail := L.truncatedIndex_add_sub u G (n := n) (k := k)
  change G.infKer (u.mapAlgebraMap F) = ⊥ at ker
  rw [ker,L.lattice_bot] at tail
  have gap := modular_gap le high low (show Y ≤ X from Sub.infComap_le_left ..)
  rw [show X ⊔ E = L.lattice G n from (L.isRay G).sup_ball le_self_add,
    ← split,← tail] at gap
  change val (L.lattice G n) - val D + L.truncatedIndex u G k ≤ _
  linarith only [gap]

end JetGeometry
