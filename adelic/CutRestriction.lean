import CutIndex

/-!
# The integral of a capped index on an interval

Only one opposite sweep is needed. The extra columns
at b and a turn off the loss outside (a,b]. For the
reverse sweep their order leaves an empty interval.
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
variable [DecidableEq I] [DecidableEq J] {a b : ℝ}

theorem restrict_deficit (le : a ≤ b) :
    ∃ (h : (J ⊕ J) ⊕ I → LocalPerm) (u : (J ⊕ J) ⊕ I → Vec),
      ∀ (B : AdelicModel F) (d : ℕ+),
        sweepDeficit B (cutMatrix p) d h u =
          ∫ t in a..b, cappedCost B p d hit(B,s,t) := by
  obtain ⟨g,x,rfl⟩ := exists_frames s
  let h : (J ⊕ J) ⊕ I → LocalPerm := Sum.elim (Sum.elim g (fun _ => 1)) (fun _ => 1)
  let u : (J ⊕ J) ⊕ I → Vec :=
    Sum.elim (Sum.elim x (fun _ => (0,b))) (fun _ => (0,a))
  have e : frames h u = Windows.mark I (Windows.mark J (frames g x) b) a := by
    funext i
    rcases i with (i|i)|i <;> simp [h,u,frames,Windows.mark,frame_zero]
  have r : frames h (-u) = Windows.mark I (Windows.mark J (frames g (-x)) (-b)) (-a) := by
    funext i
    rcases i with (i|i)|i <;> simp [h,u,frames,Windows.mark,frame_zero]
  refine ⟨h,u,fun B k => ?_⟩
  rw [(deficit_integral B (cutMatrix p) k h u (cutMatrix_onto p)).2,
    intervalIntegral.integral_of_le le,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  rw [cut_loss B _ _ h u (cutMatrix_onto p),e,r,column_reference,column_reference,
    column_reference,column_reference,cutMatrix_cap,cutMatrix_cap]
  have empty : ¬ (-a < -t ∧ -t ≤ -b) := fun w =>
    (not_lt.mpr (le.trans (neg_le_neg_iff.mp w.2))) (neg_lt_neg_iff.mp w.1)
  rw [ite_eq_right empty,add_zero]
  simp only [Set.indicator,mem_Ioc]

end HeightGeometry.Tower
