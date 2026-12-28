import LocalWindow

/-!
# Convolution with an integral flag

For a flag that varies only at integers, the metric
sum has an explicit formula at every real cut.
The other flag can have unbounded support.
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


section
variable {D : Type*} [CompleteMetricLattice D] (X Y : RealFiltration D)
  (intX : ∀ a : ℝ, X.step ⌈a⌉ = X.step a)

include intX

theorem adjacent_upper (t : ℝ) (i : ℤ) :
    (X ∔ Y).step t ≤ X.step ((i:ℝ)+1) ⊔ Y.step (t - i) := by
  have h := tendsto_const_nhds (x := X.step ((i:ℝ)+1)) |>.sup_nhds
    (Y.continuousWithinAt_step (t-i)).tendsto
  apply ge_of_tendsto h
  filter_upwards [Ioo_mem_nhdsLT (show t - (i:ℝ) - 1 < t - i by linarith)] with a ha
  have e : ⌈t-a⌉ = i + 1 := Int.ceil_eq_iff.mpr (by
    push_cast
    constructor <;> linarith [ha.1,ha.2])
  have k := step_coneAdd_le_sup X Y (t-a) a
  rw [sub_add_cancel,← intX (t-a),e,Int.cast_add,Int.cast_one] at k
  exact k

theorem finite_convolution (t : ℝ) (i : ℤ) (k : ℕ)
    (top : X.step i = ⊤) (bot : X.step ((i:ℝ)+k) = ⊥) :
    (X ∔ Y).step t = (Finset.range k).sup fun j : ℕ =>
      X.step ((i:ℝ)+j) ⊓ Y.step (t-((i:ℝ)+j)) := by
  let A (j : ℕ) := X.step ((i:ℝ)+j)
  let B (j : ℕ) := Y.step (t-((i:ℝ)+j))
  let U (j : ℕ) := (Finset.range j).sup fun l => A l ⊓ B l
  have claim (j : ℕ) : (X ∔ Y).step t ≤ U j ⊔ A j := by
    induction j with
    | zero => simp [A,top]
    | succ j ih =>
      have b : (X ∔ Y).step t ≤ B j ⊔ A (j+1) := by
        rw [sup_comm]
        simpa only [A,B,Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_natCast,
          add_assoc] using adjacent_upper X Y intX t (i+j)
      have lo : A (j+1) ≤ U j ⊔ A j := le_sup_of_le_right (X.antitone_step
        (add_le_add_right (by exact_mod_cast Nat.le_succ j) _))
      have hi : U j ≤ B j := by
        apply Finset.sup_le_iff.mpr
        intro a ha
        have l : (a:ℝ) ≤ j := by exact_mod_cast (Finset.mem_range.mp ha).le
        exact inf_le_of_right_le (Y.antitone_step (by linarith))
      refine (le_inf ih b).trans ?_
      rw [← inf_sup_assoc_of_le _ lo,sup_inf_assoc_of_le _ hi]
      simp only [U,Finset.range_add_one,Finset.sup_insert]
      rw [sup_comm (A j ⊓ B j)]
  apply le_antisymm
  · have v := claim k
    change A k = ⊥ at bot
    rw [bot,sup_bot_eq] at v
    exact v
  apply Finset.sup_le_iff.mpr
  intro a _
  simpa only [add_sub_cancel] using
    step_inf_step_le_step_coneAdd X Y ((i:ℝ)+a) (t-((i:ℝ)+a))

end

end HeightGeometry.Tower
