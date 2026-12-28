import SingleJump

/-!
# A kernel with an integral section

Reduction can enlarge a kernel. The extra identity
block gives a section, so this kernel reduces exactly.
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

theorem meet_kernel (S : M.Sub I) (p : Matrix J I K) :
    S ⊓ (⊤ : M.Sub I).infKer p = S.infKer p := by
  unfold Sub.infKer
  apply le_antisymm
  · exact Sub.le_infComap_iff.mpr ⟨inf_le_left,
      (Sub.le_infComap_iff.mp (show S ⊓ (⊤ : M.Sub I).infComap p ⊥ ≤
        (⊤ : M.Sub I).infComap p ⊥ from inf_le_right)).2⟩
  exact le_inf (Sub.infComap_le_left ..) (Sub.infComap_mono le_top le_rfl)

variable [DecidableEq J]

theorem joined_onto (p : Matrix J I K) :
    (⊤ : M.Sub (I ⊕ J)).map (p.fromCols 1) = ⊤ :=
  Sub.map_top_of_mul_eq_one (s := (0 : Matrix I J K).fromRows 1)
    (by simp [fromCols_mul_fromRows])

theorem joined_image (p : Matrix J I K) (S : M.Sub I) :
    (S.directSum (⊥ : M.Sub J)).map (p.fromCols 1) = S.map p := by
  classical
  simpa [Sub.mapSup_eq] using Sub.map_directSum_mul_fromCols S 1 p (⊥ : M.Sub J) 1

theorem reduction_graph (p : Matrix J I O) (n : ℕ) [NeZero n] :
    (L.reduction n).app ((⊤ : M.Sub (I ⊕ J)).infKer ((p.mapAlgebraMap K).fromCols 1)) =
      (⊤ : (P.adicQuotient O n).Sub (I ⊕ J)).infKer (p.fromCols 1) := by
  have h := (L.reduction n).dist_app_infComap (⊤ : M.Sub (I ⊕ J)) (p.fromCols 1) ⊥
  simpa [Sub.infKer,Sub.mapSup_eq,fromCols_map,joined_onto] using h

omit [DecidableEq J] in
theorem length_image (p : Matrix J I O) (S : M.Sub I) (n : ℕ) [NeZero n] :
    L.truncatedIndex p S n = n * (dim (S.map (p.mapAlgebraMap K)) -
      dim (((L.reduction n).app S).map p)) := by
  have h : ((L.reduction n).app S).map p ≤ (L.reduction n).app (S.map (p.mapAlgebraMap K)) :=
    (L.reduction n).map_app_le p S
  have e : (n : ℝ) * dist ((L.reduction n).app (S.map (p.mapAlgebraMap K)))
      (((L.reduction n).app S).map p) = L.truncatedIndex p S n :=
    L.mul_dist_map_eq_truncatedIndex (σ := .id O) n rfl p S
  rw [← e,dist_comm,dist_of_le h]
  congr 2
  exact (L.reduction n).dim_app _

end HeightGeometry.Tower
