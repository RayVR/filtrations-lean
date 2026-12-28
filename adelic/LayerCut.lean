import New.Foundations.Place.Pairing

/-!
# A range of consecutive layers

Taking a layer commutes with a meet or join with a
ball. The proof uses the modular law and the order of
the balls. It requires no discreteness of the valuation.
-/

noncomputable section
open MeasureTheory Filter Topology Set ValuedModule RankModule MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone
open scoped RealInnerProductSpace CatZeroCone

namespace HeightGeometry.Tower
variable {O K R I : Type} [CommRing O] [CommRing K] [Algebra O K]
  [CommRing R] [Algebra O R] [Fintype I]
  {M : RankModule K} {P : PlaceModule R}
  (L : P.IntegralStructure O M)

section
variable {D : Type*} [Lattice D] [IsModularLattice D] (X : D) {C B : D}

theorem distribute_inf (e : C ≤ B ∨ B ≤ C) :
    C ⊓ (B ⊔ X) = C ⊓ B ⊔ C ⊓ X := by
  rcases e with h|h
  · rw [inf_eq_left.mpr (h.trans le_sup_left),inf_eq_left.mpr h,
      sup_eq_left.mpr inf_le_left]
  rw [inf_eq_right.mpr h,inf_comm, sup_inf_assoc_of_le X h,inf_comm X]

theorem distribute_sup (e : C ≤ B ∨ B ≤ C) :
    C ⊔ (B ⊓ X) = (C ⊔ B) ⊓ (C ⊔ X) := by
  rcases e with h|h
  · rw [sup_eq_right.mpr h,sup_comm C (B ⊓ X),inf_sup_assoc_of_le X h,sup_comm X]
  rw [sup_eq_left.mpr (inf_le_left.trans h),sup_eq_left.mpr h,inf_eq_left.mpr le_sup_left]

end

variable (s n : ℕ) (a : ℤ) (X : P.Sub I)

theorem comparable (i j : ℤ) :
    P.ball i I ≤ P.ball j I ∨ P.ball j I ≤ P.ball i I :=
  (le_total j i).imp (fun h => ball_antitone h) (fun h => ball_antitone h)

theorem layer_join :
    layer s n (P.ball a I ⊔ X) = layer s n (P.ball a I) ⊔ layer s n X := by
  simp only [layer,Hom.app_sup,twist_ball]
  rw [distribute_inf _ (comparable ..),← sup_sup_distrib_right]

theorem layer_meet :
    layer s n (P.ball a I ⊓ X) = layer s n (P.ball a I) ⊓ layer s n X := by
  simp only [layer_eq]
  rw [sup_comm _ (P.ball _ I),distribute_sup _ (comparable ..),Hom.app_inf]
  rw [sup_comm (P.ball _ I) (P.ball a I),sup_comm (P.ball _ I) X,inf_inf_distrib_left]

theorem layer_dist (Y : P.Sub I) :
    dist (layer s n X) (layer s n Y) ≤ dist X Y := by
  let f := P.twist (-(s:ℤ))
  have h : dist (f.app X) (f.app Y) = dist X Y := by
    rw [MetricLattice.dist_eq,← Hom.app_sup,← Hom.app_inf,f.toReduction.val_sub,
      MetricLattice.dist_eq]
  unfold layer
  apply (IsSortingLattice.dist_sup_le _ _ _ _).trans
  rw [dist_self,add_zero]
  apply (IsSortingLattice.dist_inf_le _ _ _ _).trans
  rw [dist_self,zero_add]
  exact h.le

end HeightGeometry.Tower
