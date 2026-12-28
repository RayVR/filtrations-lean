import GraphReduction

/-!
# A common row for a finite sum of images

A direct sum followed by one matrix represents a sum
of images. Use the same integral matrix before and
after transport between the two generic modules.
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

open scoped NNReal
open Matrix

variable {J : Type} [Fintype J]

variable {H : Type} [Fintype H]

theorem map_sum (S : M.Sub J) (T : M.Sub H) (p : Matrix I J K) (q : Matrix I H K) :
    (S.directSum T).map (p.fromCols q) = S.map p ⊔ T.map q := by
  classical
  simpa [Sub.mapSup_eq] using Sub.map_directSum_mul_fromCols S 1 p T q

theorem reduced_sum {C : RankModule O} (r : M.Reduction (.id O) C)
    (S : M.Sub J) (T : M.Sub H) (p : Matrix I J O) (q : Matrix I H O) :
    (r.app (S.directSum T)).map (p.fromCols q) = (r.app S).map p ⊔ (r.app T).map q := by
  rw [show r.app (S.directSum T) = _ from r.isLax.map_directSum S T,map_sum]

variable {M' : RankModule K} {C C' : RankModule O} (f : M.Hom M')
  (r : M.Reduction (.id O) C) (r' : M'.Reduction (.id O) C')

theorem shared_row (X : ℕ → M.Sub I) (a : ℕ → Matrix I I O) (m : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (U : M.Sub J) (p : Matrix I J O),
      (r.app U).map p = (Finset.range m).sup (fun j => (r.app (X j)).map (a j)) ∧
      (r'.app (f.app U)).map p =
        (Finset.range m).sup (fun j => (r'.app (f.app (X j))).map (a j)) := by
  induction m with
  | zero =>
    exact ⟨I,inferInstance,⊥,0,by simp⟩
  | succ m ih =>
    obtain ⟨J,g,U,p,w,u⟩ := ih
    refine ⟨I ⊕ J,inferInstance,(X m).directSum U,(a m).fromCols p,?_⟩
    have h : f.app ((X m).directSum U) = (f.app (X m)).directSum (f.app U) :=
      f.isLax.map_directSum _ _
    rw [h,reduced_sum,reduced_sum,w,u,Finset.range_add_one,Finset.sup_insert,Finset.sup_insert]
    exact ⟨rfl,rfl⟩

end HeightGeometry.Tower
