import SliceMeet
import DepthTerm

/-!
# The local integrand on a block of layers

If both cuts lie within the block, both of their
intersection lengths lose the same boundary term.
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


variable (le : s + n ≤ m)
include le

theorem length_change (Y Z V : Q(m))
    (h : Z.1 ∈ Icc (P.ball (s+n:ℕ) I) (P.ball s I))
    (k : V.1 ∈ Icc (P.ball (s+n:ℕ) I) (P.ball s I)) :
    (m:ℝ) * (val (Y ⊓ Z) - val (Y ⊓ V)) =
      (n:ℝ) * (val (slice le Y ⊓ slice le Z) - val (slice le Y ⊓ slice le V)) := by
  have e : val (Y ⊓ Z) - val (Y ⊓ V) =
      (val (Y ⊓ Z).1 - val (Y ⊓ V).1) / m :=
    Subquotient.val_sub (Y ⊓ Z) (Y ⊓ V)
  rw [mul_sub (n:ℝ),part_length le Y Z h,part_length le Y V k,
    sub_sub_sub_cancel_right,e,meet_value,meet_value,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℝ) ≠ 0)]

theorem pair_change (Z V : Q(m))
    (h : Z.1 ∈ Icc (P.ball (s+n:ℕ) I) (P.ball s I))
    (k : V.1 ∈ Icc (P.ball (s+n:ℕ) I) (P.ball s I)) :
    (m:ℝ) * (⟪RealFiltration.indicator Z,y.map (L.reduction m).subspaceHom⟫ -
             ⟪RealFiltration.indicator V,y.map (L.reduction m).subspaceHom⟫) =
    (n:ℝ) * (⟪RealFiltration.indicator (slice le Z),y.map (L.reduction n).subspaceHom⟫ -
             ⟪RealFiltration.indicator (slice le V),y.map (L.reduction n).subspaceHom⟫) := by
  rw [CatZeroCone.inner_comm (RealFiltration.indicator Z),
    CatZeroCone.inner_comm (RealFiltration.indicator V),
    CatZeroCone.inner_comm (RealFiltration.indicator (slice le Z)),
    CatZeroCone.inner_comm (RealFiltration.indicator (slice le V)),
    inner_sub_inner_eq_lovasz,inner_sub_inner_eq_lovasz,
    RealFiltration.lovasz_map,RealFiltration.lovasz_map,
    ← lovasz_const_mul,← lovasz_const_mul]
  apply congrArg (fun χ => lovasz χ y)
  funext S
  simp only [inner_indicator_indicator]
  have ht := length_change le ((L.reduction m).app S) Z V h k
  rw [slice_reduction] at ht
  exact ht

theorem density_slice (t : ℝ)
    (a : ((P.adicFiltration O I m).step t).1 ∈ Icc (P.ball (s+n:ℕ) I) (P.ball s I))
    (z : ((L.reesFiltration x m).step t).1 ∈ Icc (P.ball (s+n:ℕ) I) (P.ball s I)) :
    density L y x m t = density L y x n (t + ((m:ℝ)-s-n)) := by
  unfold density
  rw [pair_change L y le _ _ z a,slice_rees,slice_adic]

end HeightGeometry.Tower
