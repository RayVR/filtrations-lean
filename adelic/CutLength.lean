import FirstLayer
import DepthTerm

/-!
# Intersection with a test subspace

The first difference of a length is the dimension
of the image in the residue layer. The same identity
holds for the correction from the adic filtration.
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


def cutLength (n : ℕ) [NeZero n] (t : ℝ) (S : M.Sub I) : ℝ :=
  let Y := (L.reduction n).app S
  n * (val (Y ⊓ (L.reesFiltration x n).step t) -
    val (Y ⊓ (P.adicFiltration O I n).step t))

def residue (n : ℕ) [NeZero n] (t : ℝ) (S : M.Sub I) : ℝ :=
  let Y := (L.reduction n).app S
  first (Y ⊓ (L.reesFiltration x n).step t) - first (Y ⊓ (P.adicFiltration O I n).step t)

theorem cut_one (t : ℝ) (S : M.Sub I) :
    cutLength L x 1 t S = residue L x 1 t S := by
  simp only [cutLength,residue,first_one,Nat.cast_one,one_mul]

theorem cut_difference (t : ℝ) (S : M.Sub I) :
    cutLength L x (n+1) t S - cutLength L x n t S = residue L x (n+1) t S := by
  have h := show 1 + n ≤ n+1 by omega
  have r := first_split h ((L.reduction (n+1)).app S ⊓ (L.reesFiltration x (n+1)).step t)
  have a := first_split h ((L.reduction (n+1)).app S ⊓ (P.adicFiltration O I (n+1)).step t)
  have eq : t + (((n+1:ℕ):ℝ)-(1:ℕ)-n) = t := by push_cast; ring
  rw [tail_inf,slice_reduction,slice_rees,eq] at r
  rw [tail_inf,slice_reduction,slice_adic,eq] at a
  simp only [cutLength,residue,← r,← a]
  ring

theorem first_slice (le : 0 + n ≤ m) (Y : Q(m)) :
    first (slice le Y) = first Y := by
  have h : 0 + 1 ≤ n := by have := NeZero.pos n; omega
  change val (layer 0 1 (layer 0 n Y.1)) - val (P.ball 1 I) = _
  rw [layer_layer _ h]
  rfl

theorem first_weak (le : 0 + n ≤ m) (Y Z : Q(m)) :
    first (Y ⊓ Z) ≤ first (slice le Y ⊓ slice le Z) := by
  rw [← first_slice le (Y ⊓ Z)]
  exact first_mono (le_inf ((slice le).monotone inf_le_left)
    ((slice le).monotone inf_le_right))

theorem first_adic (le : 0 + n ≤ m) (Y : Q(m)) (t : ℝ) :
    first (Y ⊓ (P.adicFiltration O I m).step t) =
      first (slice le Y ⊓ slice le ((P.adicFiltration O I m).step t)) := by
  rw [← first_slice le (Y ⊓ (P.adicFiltration O I m).step t),inf_comm,inf_comm (slice le Y)]
  apply congrArg
  apply Subtype.ext
  rw [meet_value]
  change layer 0 n (_ ⊓ Y).1 = layer 0 n ((P.adicFiltration O I m).step t).1 ⊓ layer 0 n Y.1
  rw [meet_value,coe_step_adicFiltration,layer_meet]

end HeightGeometry.Tower
