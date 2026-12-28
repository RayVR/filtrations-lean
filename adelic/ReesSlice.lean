import LayerSlice
import BoundedArc

/-!
# Each consecutive block has its own Rees filtration

The block starts at order s and has length n.
Deleting the last orders translates the time coordinate.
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

theorem meet_value (X Y : Q(n)) : (X ⊓ Y).1 = X.1 ⊓ Y.1 :=
  Subquotient.coe_infComap (by simp)

theorem join_value (X Y : Q(n)) : (X ⊔ Y).1 = X.1 ⊔ Y.1 :=
  Subquotient.coe_mapSup (by simp)

variable (le : s + n ≤ m)
include le

theorem slice_between (a : ℝ) {X Y : Q(m)}
    (h : Y ∈ uIcc ((P.adicFiltration O I m).step a) X) :
    slice le Y ∈ uIcc (slice le ((P.adicFiltration O I m).step a)) (slice le X) := by
  let C := (P.adicFiltration O I m).step a
  have l := (slice le).monotone h.1
  have u := (slice le).monotone h.2
  have eqi : slice le (C ⊓ X) = slice le C ⊓ slice le X :=
    Subtype.ext (by
      rw [meet_value]
      change layer s n (C ⊓ X).1 = layer s n C.1 ⊓ layer s n X.1
      rw [meet_value]
      exact layer_meet s n (m - (-⌈a⌉).toNat : ℕ) X.1)
  have eqs : slice le (C ⊔ X) = slice le C ⊔ slice le X :=
    Subtype.ext (by
      rw [join_value]
      change layer s n (C ⊔ X).1 = layer s n C.1 ⊔ layer s n X.1
      rw [join_value]
      exact layer_join s n (m - (-⌈a⌉).toNat : ℕ) X.1)
  exact ⟨eqi.ge.trans l,u.trans eqs.le⟩

theorem slice_rees (x : RealFiltration (M.Sub I)) (t : ℝ) :
    slice le ((L.reesFiltration x m).step t) =
      (L.reesFiltration x n).step (t + ((m:ℝ)-s-n)) := by
  let d := (m:ℝ)-s-n
  have e := sum_test (slice (O := O) (P := P) (I := I) le)
    ⟨m,NeZero.pos m⟩ (slice_bound le)
    (L.reesFiltration x m) ((P.adicFiltration O I n).shift (-d))
    (x.map (L.reduction n).subspaceHom)
  have k : ∀ a b : ℝ, slice le ((L.reesFiltration x m).step (a+b)) ∈
      uIcc (((P.adicFiltration O I n).shift (-d)).step a)
        ((x.map (L.reduction n).subspaceHom).step b) := by
    intro a b
    have w := slice_between le a
      (step_coneAdd_mem_uIcc (P.adicFiltration O I m) (x.map (L.reduction m).subspaceHom) a b)
    change slice le ((L.reesFiltration x m).step (a+b)) ∈ uIcc
      (((P.adicFiltration O I n).shift (-d)).step a) ((L.reduction n).app (x.step b))
    rw [step_shift,sub_neg_eq_add,← slice_adic le,← slice_reduction L le]
    exact w
  have h := e k t
  rw [shift_coneAdd,step_shift,sub_neg_eq_add] at h
  exact h

end HeightGeometry.Tower
