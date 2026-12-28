import ReesConvolution

/-!
# The length of a reduced subspace inside an adic step

Compatibility of a ray across depths gives the length
of its sum with the ball. Modularity gives the intersection.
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


theorem layer_step {j : ℕ} (h : j ≤ n) :
    ((P.adicFiltration O I n).step (-(n:ℝ)+j)).1 = P.ball j I := by
  rw [coe_step_adicFiltration,Int.ceil_add_natCast,Int.ceil_neg,Int.floor_natCast]
  exact congrArg (P.ball · I) (by omega)

theorem layer_length (S : M.Sub I) {j : ℕ} (h : j ≤ n) :
    n * dim ((L.reduction n).app S ⊓ (P.adicFiltration O I n).step (-(n:ℝ)+j)) =
      ((n:ℝ)-j) * dim S := by
  let Z := (L.reduction n).app S ⊓ (P.adicFiltration O I n).step (-(n:ℝ)+j)
  have e : val Z.1 = n * dim Z + val (P.ball n I) := Subquotient.val_coe Z
  have eq : Z.1 = L.lattice S n ⊓ P.ball j I := by
    unfold Z
    rw [meet_value,layer_step h]
    rfl
  have k := val_sup_add_val_inf (L.lattice S n) (P.ball j I)
  rw [(L.isRay S).sup_ball h,L.val_lattice,L.val_lattice,← eq,e,val_ball,val_ball] at k
  push_cast at k
  change n * dim Z = _
  linarith only [k]

theorem adic_length {j : ℕ} (h : j ≤ n) :
    n * dim ((P.adicFiltration O I n).step (-(n:ℝ)+j)) =
      ((n:ℝ)-j) * Fintype.card I := by
  have u : n * dim ((P.adicFiltration O I n).step (-(n:ℝ)+j)) + val (P.ball n I) =
      val (((P.adicFiltration O I n).step (-(n:ℝ)+j)).1) :=
    (Subquotient.val_coe ((P.adicFiltration O I n).step (-(n:ℝ)+j))).symm
  rw [layer_step h,val_ball,val_ball] at u
  push_cast at u
  linarith only [u]

end HeightGeometry.Tower
