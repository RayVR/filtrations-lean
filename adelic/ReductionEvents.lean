import StrictEvents

/-!
# Exactness of reduction inside a flat

For a fixed reduction, exactness on an intersection is
equivalent to exactness on the sum. The elements for which
this holds against every element of a given sublattice
form a closed sublattice if the original one is closed.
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


theorem reduction_iff (S T : G.Sub I) :
    r.app (S ⊓ T) = r.app S ⊓ r.app T ↔
    r.app (S ⊔ T) = r.app S ⊔ r.app T := by
  have i : r.app (S ⊓ T) ≤ r.app S ⊓ r.app T :=
    le_inf (r.subspaceHom.monotone' inf_le_left) (r.subspaceHom.monotone' inf_le_right)
  have s : r.app S ⊔ r.app T ≤ r.app (S ⊔ T) :=
    sup_le (r.subspaceHom.monotone' le_sup_left) (r.subspaceHom.monotone' le_sup_right)
  have eq : dim (r.app (S ⊔ T)) + dim (r.app (S ⊓ T)) =
      dim (r.app S ⊔ r.app T) + dim (r.app S ⊓ r.app T) := by
    refine Eq.trans ?_ (val_sup_add_val_inf (r.app S) (r.app T)).symm
    change _ = dim (r.app S) + dim (r.app T)
    simp only [r.dim_app]
    exact val_sup_add_val_inf S T
  constructor
  · intro h
    rw [h] at eq
    exact (eq_of_le_of_val_le s (add_right_cancel eq).le).symm
  intro h
  rw [h] at eq
  exact eq_of_le_of_val_le i (add_left_cancel eq).ge

theorem reduction_on_pair (dis : D.IsDistributive) (x : X ∈ D) (z : Z ∈ D)
    (cover : X ⊔ Z = ⊤) (away : r.app X ⊓ r.app Z = ⊥)
    (Y : G.Sub Unit) (y : Y ∈ D) :
    r.app (X ⊔ Y) = r.app X ⊔ r.app Y := by
  have k : X ⊔ Y = X ⊔ (Y ⊓ Z) := by
    have e : Y = (Y ⊓ X) ⊔ (Y ⊓ Z) := by
      rw [← dis _ y _ x _ z,cover,inf_top_eq]
    calc X ⊔ Y = X ⊔ ((Y ⊓ X) ⊔ (Y ⊓ Z)) := congrArg (X ⊔ ·) e
         _ = _ := by rw [← sup_assoc,sup_eq_left.mpr (inf_le_right : Y ⊓ X ≤ X)]
  apply le_antisymm _ (sup_le (r.subspaceHom.monotone' le_sup_left)
    (r.subspaceHom.monotone' le_sup_right))
  have sep : r.app X ⊓ r.app (Y ⊓ Z) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf le_rfl (r.subspaceHom.monotone' inf_le_right)).trans_eq away)
  change r.app (X ⊔ Y) ≤ r.app X ⊔ r.app Y
  rw [k,reduction_sum r sep]
  exact sup_le_sup le_rfl (r.subspaceHom.monotone' inf_le_left)

theorem stable_sum (x : ∀ Z ∈ D, r.app (X ⊔ Z) = r.app X ⊔ r.app Z)
    (y : ∀ Z ∈ D, r.app (Y ⊔ Z) = r.app Y ⊔ r.app Z) (hy : Y ∈ D) :
    ∀ Z ∈ D, r.app (X ⊔ Y ⊔ Z) = r.app (X ⊔ Y) ⊔ r.app Z := by
  intro Z hz
  rw [sup_assoc,x _ (D.sup_mem hy hz),y _ hz,x _ hy,sup_assoc]

theorem stable_inter (x : ∀ Z ∈ D, r.app (X ⊔ Z) = r.app X ⊔ r.app Z)
    (y : ∀ Z ∈ D, r.app (Y ⊔ Z) = r.app Y ⊔ r.app Z) (hy : Y ∈ D) :
    ∀ Z ∈ D, r.app ((X ⊓ Y) ⊔ Z) = r.app (X ⊓ Y) ⊔ r.app Z := by
  intro Z hz
  apply (reduction_iff r _ _).mp
  have l := fun T h => (reduction_iff r X T).mpr (x T h)
  rw [inf_assoc,l _ (D.inf_mem hy hz),(reduction_iff r Y Z).mpr (y _ hz),l _ hy,inf_assoc]

theorem stable_closed (Z : G.Sub Unit) :
    IsClosed {X | r.app (X ⊔ Z) = r.app X ⊔ r.app Z} := by
  have c : Continuous (fun X : G.Sub Unit => r.app X) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun U V => by simpa using r.dist_app_le U V)).continuous
  exact isClosed_eq (c.comp (continuous_id.sup continuous_const)) (c.sup continuous_const)

end HeightGeometry.Tower
