import TotalContact
import DepthEquivalence

/-!
# Individual local pairings from one total contact function

Assume a map of the generic rank modules. The input
is one extended nonnegative value for each pair of
subspaces in each power. Only the graph tests are used.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable (B : AdelicModel F) (f : A.M.Hom B.M)
  {I : Type} [Fintype I] {n : ℕ} [NeZero n]
local notation "L'" => (LocalLattices.toIntegralStructure (B.lattices v))
local notation "r" => (reduction L n)
local notation "r'" => (reduction L' n)

theorem isolated_rank [DecidableEq I] {J : Type} [Fintype J]
    (p : Matrix I J (𝓞 F)) (U : A.M.Sub J)
    {a b : 𝓞 F} (ha : a ≠ 0) (u : divisor a v = n) (hb : b ∈ v.asIdeal^n)
    (away : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v →
      (a ≠ 0 ∧ divisor a w = 0) ∨ (b ≠ 0 ∧ divisor b w = 0)) :
    graphCost A (withScalars p a b) (withSpaces A I U) = ENNReal.ofReal
      (v.normalizedLogNorm * (n * (Fintype.card I - dim (((r).app U).map p)))) := by
  rw [isolated_total A v p U ha u hb away]
  rw [length_image]
  congr 2
  ring

theorem cost_reads_image [DecidableEq I] {J : Type} [Fintype J] (p : Matrix I J (𝓞 F))
    (U : A.M.Sub J) (T : B.M.Sub J)
    (same : ∀ a b, graphCost A (withScalars p a b) (withSpaces A I U) =
      graphCost B (withScalars p a b) (withSpaces B I T)) :
    dim (((r).app U).map p) = dim (((r').app T).map p) := by
  obtain ⟨a,b,ha,u,hb,k⟩ := separate_places v n
  have e := same a b
  rw [isolated_rank A v p U ha u hb k,isolated_rank B v p T ha u hb k] at e
  have hi {M : RankModule (𝓞 F)} (X : M.Sub I) :
      0 ≤ v.normalizedLogNorm * (n * (Fintype.card I - dim X)) :=
    mul_nonneg v.normalizedLogNorm_pos.le (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr ((dim_mono le_top).trans_eq dim_top)))
  have h := (ENNReal.ofReal_eq_ofReal_iff (hi _) (hi _)).mp e
  exact sub_right_injective (mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0)
    (mul_left_cancel₀ v.normalizedLogNorm_pos.ne' h))

def SameTotals : Prop := ∀ {I : Type} [Fintype I] (S T : A.M.Sub I),
  totalContact A S T = totalContact B (f.app S) (f.app T)

variable {A B f}
theorem SameTotals.graph (h : SameTotals A B f) {J : Type} [Fintype J] [DecidableEq I]
    (p : Matrix I J (𝓞 F)) (U : A.M.Sub J) :
    graphCost A p U = graphCost B p (f.app U) := by
  have g := h (U.directSum (⊥ : A.M.Sub I))
    ((⊤ : A.M.Sub (J ⊕ I)).infKer ((p.mapAlgebraMap F).fromCols 1))
  have a : f.app (U.directSum (⊥ : A.M.Sub I)) = (f.app U).directSum (⊥ : B.M.Sub I) :=
    (f.isLax.map_directSum _ _).trans (by rw [Reduction.app_bot])
  rw [a,Hom.app_infKer,Reduction.app_top] at g
  exact g

theorem transport_spaces {J : Type} [Fintype J] (I : Type) [Fintype I]
    (U : A.M.Sub J) :
    f.app (withSpaces A I U) = withSpaces B I (f.app U) := by
  have e {J : Type} [Fintype J] (X : A.M.Sub J) :
      f.app (X.directSum (⊤ : A.M.Sub I)) =
        (f.app X).directSum (⊤ : B.M.Sub I) :=
    (f.isLax.map_directSum _ _).trans (by rw [Reduction.app_top])
  rw [withSpaces,e,e,withSpaces]

theorem SameTotals.indices (h : SameTotals A B f) : Indices A v B f n := by
  classical
  intro I J _ _ p U
  have e := cost_reads_image A v B (n := n) p U (f.app U) (fun a b => by
    rw [SameTotals.graph h,transport_spaces])
  change (L).truncatedIndex p U n = (L').truncatedIndex p (f.app U) n
  rw [length_image,length_image,e,← f.app_map,f.dim_app]

end HeightGeometry.Tower
