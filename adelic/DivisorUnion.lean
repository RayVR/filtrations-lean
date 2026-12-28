import SumIndex

/-!
# The support intersection controls the error in both directions

Reduction can enlarge a join. Its rank is at most the sum
of the original two ranks. This upper bound and the inclusion
of the two reduced summands suffice for both estimates.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix
  PlaceModule PlaceModule.IntegralStructure MetricLattice CompleteMetricLattice
  CatZeroCone FiltrationPairing Filter Topology
open scoped RealInnerProductSpace NNReal
namespace JetGeometry

variable {O F R : Type} [CommRing O] [Field F] [Algebra O F] [CommRing R] [Algebra O R]
  {M : RankModule F} {P : PlaceModule R} (L : P.IntegralStructure O M)

theorem intersection_error {K : Type*} [Lattice K] [ValuedLattice K]
    {A B S T V W Y Z : K}
    (hs : S ≤ A) (ht : T ≤ B) (hv : V ≤ A) (hw : W ≤ B)
    (sy : S ⊔ T ≤ Y) (vz : V ⊔ W ≤ Z) (ry : val Y ≤ val S + val T)
    (rz : val Z ≤ val V + val W) :
    |val (Y ⊓ Z) - (val (S ⊓ V) + val (T ⊓ W))| ≤ val (A ⊓ B) := by
  have sub : (S ⊔ V) ⊔ (T ⊔ W) ≤ Y ⊔ Z := by
    rw [sup_sup_sup_comm]
    exact sup_le_sup sy vz
  have cross : (S ⊔ V) ⊓ (T ⊔ W) ≤ A ⊓ B := inf_le_inf (sup_le hs hv) (sup_le ht hw)
  have low : (S ⊓ V) ⊔ (T ⊓ W) ≤ Y ⊓ Z :=
    le_inf ((sup_le_sup inf_le_left inf_le_left).trans sy)
      ((sup_le_sup inf_le_right inf_le_right).trans vz)
  have meet : (S ⊓ V) ⊓ (T ⊓ W) ≤ A ⊓ B :=
    inf_le_inf (inf_le_left.trans hs) (inf_le_left.trans ht)
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · linarith only [val_mono sub,val_mono cross,ry,rz,val_sup_add_val_inf S V,
      val_sup_add_val_inf T W,val_sup_add_val_inf (S ⊔ V) (T ⊔ W),val_sup_add_val_inf Y Z]
  linarith only [val_mono low,val_mono meet,val_sup_add_val_inf (S ⊓ V) (T ⊓ W)]

theorem contact_error {A B S T V W : M.Sub Unit} (hs : S ≤ A) (ht : T ≤ B)
    (hv : V ≤ A) (hw : W ≤ B) (n : ℕ) :
    let p := fun G H => L.pairing.pair (indicator G) ((n:ℝ≥0) • indicator H)
    |p (S ⊔ T) (V ⊔ W) - (p S V + p T W)| ≤ p A B := by
  obtain rfl | pos := Nat.eq_zero_or_pos n
  · simp [BusemannPairing.zero_right]
  lift n to ℕ+ using pos
  let π := L.reduction n
  have mono := π.isLax.monotone (ι := Unit)
  have join (D E : M.Sub Unit) : π.app D ⊔ π.app E ≤ π.app (D ⊔ E) :=
    sup_le (mono le_sup_left) (mono le_sup_right)
  have cap (D E : M.Sub Unit) : dim (π.app (D ⊔ E)) ≤ dim (π.app D) + dim (π.app E) := by
    rw [π.dim_app,π.dim_app,π.dim_app]
    linarith only [val_sup_add_val_inf D E,val_nonneg (D ⊓ E)]
  dsimp only
  rw [pair_reduced,pair_reduced,pair_reduced,pair_reduced,← mul_add,← mul_sub,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
  exact mul_le_mul_of_nonneg_left
    (intersection_error (mono hs) (mono ht) (mono hv) (mono hw) (join S T) (join V W)
      (cap S T) (cap V W)) (by positivity)

end JetGeometry
