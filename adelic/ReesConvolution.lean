import FiniteConvolution

/-!
# Rees cuts at arbitrary thresholds

The cut uses exactly the n sampled steps with
thresholds t+1 through t+n on the given flag.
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


theorem adic_top (n : ℕ) [NeZero n] {t : ℝ} (ht : t ≤ -(n:ℝ)) :
    (P.adicFiltration O I n).step t = ⊤ := by
  have r : ⌈t⌉ ≤ -(n:ℤ) := Int.ceil_le.mpr (by push_cast; exact ht)
  apply Subtype.ext
  rw [coe_step_adicFiltration]
  change _ = P.ball 0 I
  exact congrArg (P.ball · I) (by omega)

theorem rees_convolution (n : ℕ) [NeZero n] (t : ℝ) :
    (L.reesFiltration x n).step t = (Finset.range n).sup fun j : ℕ =>
      (P.adicFiltration O I n).step (-(n:ℝ)+j) ⊓
        (L.reduction n).app (x.step (t - (-(n:ℝ)+j))) := by
  have h := finite_convolution (P.adicFiltration O I n) (x.map (L.reduction n).subspaceHom)
    (fun a => Subtype.ext (by rw [coe_step_adicFiltration,coe_step_adicFiltration,
      Int.ceil_intCast])) t (-(n:ℤ)) n
    (adic_top n (by push_cast; exact le_rfl)) (adic_bot n (by push_cast; linarith))
  rw [Int.cast_neg,Int.cast_natCast] at h
  exact h

theorem rees_same {x' : RealFiltration (M.Sub I)} (n : ℕ) [NeZero n] {t u : ℝ}
    (same : ∀ j : ℕ, j < n → x.step (t - (-(n:ℝ)+j)) = x'.step (u - (-(n:ℝ)+j))) :
    (L.reesFiltration x n).step t = (L.reesFiltration x' n).step u := by
  rw [rees_convolution,rees_convolution]
  apply Finset.sup_congr rfl
  intro i hi
  rw [same i (Finset.mem_range.mp hi)]

theorem rees_sample (n : ℕ) [NeZero n] {t : ℝ} (T : M.Sub I)
    (same : ∀ j : ℕ, j < n → x.step (t - (-(n:ℝ)+j)) = T) :
    (L.reesFiltration x n).step t = (L.reduction n).app T := by
  rw [rees_convolution]
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun i hi => inf_le_of_right_le ?_
    rw [same i (Finset.mem_range.mp hi)]
  refine le_trans ?_ (Finset.le_sup (Finset.mem_range.mpr (NeZero.pos n)))
  rw [same 0 (NeZero.pos n),Nat.cast_zero,add_zero,adic_top n le_rfl,top_inf_eq]

end HeightGeometry.Tower
