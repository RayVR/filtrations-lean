import MaskImages

/-!
# Reduction on complementary events

The reduction need not preserve joins. If two
images are disjoint, their join is preserved, by
dimension. This applies to all parts of the two events.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J H : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype H]
open ValuedLattice CompleteMetricLattice RealFiltration
variable {K : Type} [CommRing K] [Algebra O K] {G : RankModule K}
  (r : G.Reduction (.id O) M) {D : Sublattice (G.Sub Unit)}
  {X Y Z : G.Sub Unit}

theorem reduction_sum (away : r.app X ⊓ r.app Y = ⊥) :
    r.app (X ⊔ Y) = r.app X ⊔ r.app Y := by
  symm
  apply MetricLattice.eq_of_le_of_val_le (sup_le (r.subspaceHom.monotone' le_sup_left)
    (r.subspaceHom.monotone' le_sup_right))
  have k := val_sup_add_val_inf (r.app X) (r.app Y)
  rw [away,val_bot,add_zero] at k
  change val (r.app (X ⊔ Y)) ≤ val (r.app X ⊔ r.app Y)
  rw [k]
  change dim (r.app (X ⊔ Y)) ≤ dim (r.app X) + dim (r.app Y)
  rw [r.dim_app,r.dim_app,r.dim_app]
  have h : 0 ≤ val (X ⊓ Y) := val_bot.symm.le.trans (val_mono bot_le)
  exact (le_add_of_nonneg_right h).trans_eq (val_sup_add_val_inf X Y)

theorem reduction_complements (away : X ⊓ Y = ⊥)
    (all : r.app X ⊔ r.app Y = ⊤) :
    X ⊔ Y = ⊤ ∧ r.app X ⊓ r.app Y = ⊥ := by
  have g := val_sup_add_val_inf X Y
  rw [away,val_bot,add_zero] at g
  have k := val_sup_add_val_inf (r.app X) (r.app Y)
  rw [all] at k
  have e : val (⊤ : M.Sub Unit) + val (r.app X ⊓ r.app Y) = val (X ⊔ Y) :=
    k.trans ((congrArg₂ (· + ·) (r.dim_app X) (r.dim_app Y)).trans g.symm)
  have t : val (⊤ : M.Sub Unit) = val (⊤ : G.Sub Unit) := dim_top.trans dim_top.symm
  rw [t] at e
  have z : 0 ≤ val (r.app X ⊓ r.app Y) := val_bot.symm.le.trans (val_mono bot_le)
  exact ⟨MetricLattice.eq_of_le_of_val_le le_top ((le_add_of_nonneg_right z).trans_eq e),
    (MetricLattice.eq_of_le_of_val_le bot_le (by
      rw [val_bot]
      linarith only [e,val_mono (show X ⊔ Y ≤ ⊤ from le_top)])).symm⟩

theorem separate_box (dis : D.IsDistributive) (x : X ∈ D) (y : Y ∈ D) (z : Z ∈ D)
    (all : X ⊔ Y = ⊤) (away : r.app X ⊓ r.app Y = ⊥)
    (U : J → G.Sub Unit) (inside : ∀ j, U j ∈ D) (p : Matrix I J O) :
    dim ((Sub.box fun j => r.app (Z ⊓ U j)).map p) =
      dim ((Sub.box fun j => r.app (Z ⊓ X ⊓ U j)).map p) +
      dim ((Sub.box fun j => r.app (Z ⊓ Y ⊓ U j)).map p) := by
  have l (j) : r.app (Z ⊓ X ⊓ U j) ≤ r.app X :=
    r.subspaceHom.monotone' (inf_le_left.trans inf_le_right)
  have u (j) : r.app (Z ⊓ Y ⊓ U j) ≤ r.app Y :=
    r.subspaceHom.monotone' (inf_le_left.trans inf_le_right)
  have e (j) : r.app (Z ⊓ U j) = r.app (Z ⊓ X ⊓ U j) ⊔ r.app (Z ⊓ Y ⊓ U j) := by
    rw [← reduction_sum r (le_bot_iff.mp ((inf_le_inf (l j) (u j)).trans_eq away)),
      inf_right_comm Z X,inf_right_comm Z Y,← dis _ (D.inf_mem z (inside j)) _ x _ y,all,inf_top_eq]
  simp_rw [e]
  exact add_images p _ _ l u away

end HeightGeometry.Tower
