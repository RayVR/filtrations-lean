import SlicePair

/-!
# Adding one layer

To the left of the boundary, omit the deepest layer
and translate the cut. To its right, omit the first layer.
The latter step uses the bound on the jumps.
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

local notation "Q(" d ")" => ValuedModule.Sub (RankModule.toValuedModule (PlaceModule.adicQuotient O P d)) I
variable {m n s : ℕ} [NeZero m] [NeZero n]

variable (y x : RealFiltration (M.Sub I))


theorem after_adic (lo : 0 ≤ x) (m : ℕ) [NeZero m] :
    P.adicFiltration O I m ≤ L.reesFiltration x m := by
  have h := RealFiltration.map_mono (L.reduction m).subspaceHom lo
  rw [RealFiltration.map_zero] at h
  simpa only [coneAdd_zero] using!
    coneAdd_mono (le_refl (P.adicFiltration O I m)) h

theorem before_shift {b : ℝ} (hi : x ≤ const b) (m : ℕ) [NeZero m] :
    L.reesFiltration x m ≤ (P.adicFiltration O I m).shift b := by
  have h := RealFiltration.map_mono (L.reduction m).subspaceHom hi
  rw [RealFiltration.map_const] at h
  simpa only [coneAdd_const] using!
    coneAdd_mono (le_refl (P.adicFiltration O I m)) h

theorem density_left (lo : 0 ≤ x) {t : ℝ} (ht : t ≤ -1) :
    density L y x (n+1) t = density L y x n (t+1) := by
  have r : ⌈t⌉ ≤ -1 := Int.ceil_le.mpr (by simpa using ht)
  have a : P.ball (0+n:ℕ) I ≤ ((P.adicFiltration O I (n+1)).step t).1 := by
    rw [coe_step_adicFiltration]
    exact ball_antitone (by omega)
  have z := a.trans (Subquotient.coe_le_coe.2 (after_adic L x lo (n+1) t))
  have eq := density_slice L y x (show 0 + n ≤ n+1 by omega) t
    ⟨a,by simpa only [Nat.cast_zero] using ((P.adicFiltration O I (n+1)).step t).2.2⟩
    ⟨z,by simpa only [Nat.cast_zero] using ((L.reesFiltration x (n+1)).step t).2.2⟩
  rw [show ((n+1:ℕ):ℝ) - (0:ℕ) - n = 1 by push_cast; ring] at eq
  exact eq

theorem density_right (lo : 0 ≤ x) (hi : x ≤ const n) {t : ℝ} (ht : -1 < t) :
    density L y x (n+1) t = density L y x n t := by
  have r : -(n:ℤ)-1 < ⌈t-n⌉ := Int.lt_ceil.mpr (by push_cast; linarith)
  have b : (((P.adicFiltration O I (n+1)).shift n).step t).1 ≤ P.ball (1:ℕ) I := by
    rw [step_shift,coe_step_adicFiltration]
    exact ball_antitone (by omega)
  have z := (Subquotient.coe_le_coe.2 (before_shift L x hi (n+1) t)).trans b
  have a := (Subquotient.coe_le_coe.2 (after_adic L x lo (n+1) t)).trans z
  have eq := density_slice L y x (show 1 + n ≤ n+1 by omega) t
    ⟨by rw [Nat.add_comm]; exact ((P.adicFiltration O I (n+1)).step t).2.1,a⟩
    ⟨by rw [Nat.add_comm]; exact ((L.reesFiltration x (n+1)).step t).2.1,z⟩
  rw [show ((n+1:ℕ):ℝ) - (1:ℕ) - n = 0 by push_cast; ring,add_zero] at eq
  exact eq

end HeightGeometry.Tower
