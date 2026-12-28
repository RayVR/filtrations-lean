import CutRestriction
import TotalGain

/-!
# A local rank integral as one finite maximum

The two generators of a prime power are available up
to time zero. The extra identity columns confine the
loss to (t,0]. Its value is independent of every
other prime and of any further increase in depth.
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

theorem window_integral (le : t ≤ 0) :
    ∃ (Q : Matrix I ((J ⊕ I) ⊕ I) (𝓞 F)) (d : ℕ+),
      ∀ (B : AdelicModel F) (k : ℕ+),
        (∫ u in t..(0:ℝ), cappedCost B Q (d*k) hit(B,Windows.twice I s 0 0,u)) =
          placeWindow B v p s n t := by
  classical
  obtain ⟨a,b,ha,w,hb,away⟩ := separate_places v n
  obtain ⟨j,hj⟩ := ((grow_at v).eventually (eventually_ge_atTop n)).exists
  refine ⟨withScalars p a b,denominator j,fun B k => ?_⟩
  have h : n ≤ orderAt (denominator j*k) v := by
    rw [order_mul]
    exact le_trans hj (Nat.le_add_right _ _)
  rw [← isolate_area B v p _ s ha w hb away le h,areaLoss]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le le]
  intro u hu
  dsimp only
  rw [free_columns B (I := I) s hu.2,← modular_expansion,
    augmented_onto B p _ ha,dim_top]

theorem window_maximum (le : t ≤ 0) :
    ∃ (K R : Type) (_ : Fintype K) (_ : Fintype R) (Q : Matrix R K (𝓞 F))
      (g : K → LocalPerm) (z : K → Vec) (d : ℕ+), Function.Surjective Q.mulVec ∧
      ∀ B : AdelicModel F,
        0 ≤ placeWindow B v p s n t ∧
        sweepGain B Q g z d d = placeWindow B v p s n t ∧
        totalGain B Q g z = ENNReal.ofReal (placeWindow B v p s n t) := by
  classical
  obtain ⟨q,d,e⟩ := window_integral v p s (n := n) le
  obtain ⟨h,u,eq⟩ := restrict_deficit q (Windows.twice I s 0 0) le
  refine ⟨_,_,inferInstance,inferInstance,cutMatrix q,h,u,d,cutMatrix_onto q,fun B => ?_⟩
  exact gain_attained B _ d h u (cutMatrix_onto q) (fun k => (eq B _).trans (e B k))

end HeightGeometry.Tower
