import SparseIndex
import GenerateRows

/-!
# Realization of a finite interval with at most three terms per row

Give each intermediate variable the upper endpoint as its score.
This choice works for both directions of the sweep.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (p : Matrix I J (𝓞 F)) (q : Matrix I H (𝓞 F)) (d : ℕ+)
  (U : A.M.Sub J) (V : A.M.Sub H)
open AdelicModel Tensor MeasureTheory
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
open Discrete Discrete.PartitionProfile Gaussian
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
variable (x : RealFiltration (A.M.Sub J)) (y : RealFiltration (A.M.Sub H))
  (g : J → LocalPerm) (z : J → Vec)
local notation "in₀(" A "," w ")" => (Windows.input (AdelicModel.toGaussianModel A) w)
variable (s : J → Label) {t : ℝ}
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (in₀(A,s)) t)
local notation "full" => (Real.log d * Fintype.card I)
variable {n : ℕ} [NeZero n]
local notation "X(" t ")" => hit(A,frames g z,t)
local notation "Y(" t ")" => hit(A,frames g (-z),(-t))
variable (onto : Function.Surjective p.mulVec) (τ : ℝ)
local notation "gen(" t ")" => (dim (Sub.map K(p) X(t) ⊓ Sub.map K(p) Y(t)))
local notation "score(" d "," t ")" => (cutValue A p p d X(t) Y(t))
variable {a b : ℝ} {S : Set (𝓞 F)}

theorem sparse_restriction (hs : 1 ∈ S) (gen : AddSubgroup.closure S = ⊤) (le : a ≤ b) :
    ∃ (X R : Type) (_ : Fintype X) (_ : Fintype R) (Q : Matrix R X (𝓞 F))
      (h : X → LocalPerm) (u : X → Vec), Function.Surjective Q.mulVec ∧ RowWidth S 3 Q ∧
      (∀ j, (u j).2 = a ∨ (u j).2 = b ∨ ∃ i, (u j).2 = (s i).2) ∧
      ∀ (B : AdelicModel F) (d : ℕ+), sweepDeficit B Q d h u =
        ∫ t in a..b, cappedCost B p d hit(B,s,t) := by
  classical
  obtain ⟨K,_,_,f,c,D,E,de,ed,eq,hf,hc,hd⟩ := rows_of_generators hs gen (-p)
  have e₀ : -(f * E * c) = p := by rw [eq,neg_neg]
  have onto := sparseCut_onto f c D E de
  obtain ⟨g,x,rfl⟩ := exists_frames s
  let h : ((J ⊕ J) ⊕ I) ⊕ K → LocalPerm :=
    Sum.elim (Sum.elim (Sum.elim g (fun _ => 1)) (fun _ => 1)) (fun _ => 1)
  let u : ((J ⊕ J) ⊕ I) ⊕ K → Vec :=
    Sum.elim (Sum.elim (Sum.elim x (fun _ => (0,b))) (fun _ => (0,a))) (fun _ => (0,b))
  have e : frames h u = Windows.mark K (Windows.mark I (Windows.mark J (frames g x) b) a) b := by
    funext i
    rcases i with ((i|i)|i)|i <;> simp [h,u,frames,Windows.mark,frame_zero]
  have r : frames h (-u) =
      Windows.mark K (Windows.mark I (Windows.mark J (frames g (-x)) (-b)) (-a)) (-b) := by
    funext i
    rcases i with ((i|i)|i)|i <;> simp [h,u,frames,Windows.mark,frame_zero]
  refine ⟨_,_,inferInstance,inferInstance,_,h,u,onto,sparseCut_width hs hf hc hd,?_,fun B k => ?_⟩
  · rintro (((i|i)|i)|i)
    · exact .inr (.inr ⟨i,rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inl rfl)
  rw [(deficit_integral B _ k h u onto).2,
    intervalIntegral.integral_of_le le,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  rw [cut_loss B _ _ h u onto,e,r]
  simp only [column_reference,sparseCut_cap B p k _ f c D E de ed e₀,cutMatrix_cap]
  have empty : ¬ (-a < -t ∧ -t ≤ -b) := fun w =>
    (not_lt.mpr (le.trans (neg_le_neg_iff.mp w.2))) (neg_lt_neg_iff.mp w.1)
  rw [ite_eq_right empty,add_zero]
  simp only [Set.indicator,mem_Ioc]

end HeightGeometry.Tower
