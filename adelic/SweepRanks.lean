import PlaceWindow

/-!
# Recover a whole local tower from opposite sweeps

At a single prime, only the depth at that prime has to
grow. The convergence is pointwise in the experiments.
The matrices can all have an identity block.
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
variable (B : AdelicModel F) {n : ℕ} [NeZero n]
local notation "L'" => (LocalLattices.toIntegralStructure (B.lattices v))
local notation "r'(" k ")" => (reduction L' k)

def ConvergeSweeps (A B : AdelicModel F) (D : ℕ → ℕ+) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (p : Matrix I J (𝓞 F)) (g : J ⊕ I → LocalPerm) (z : J ⊕ I → Vec),
    Tendsto (fun k => arithmeticSweep A (p.fromCols 1) (D k) g z -
      arithmeticSweep B (p.fromCols 1) (D k) g z) atTop (𝓝 0)

variable {A B} {D : ℕ → ℕ+}

theorem ConvergeSweeps.loss (h : ConvergeSweeps A B D) (le : t ≤ 0) :
    Tendsto (fun k => areaLoss A p (D k) s t - areaLoss B p (D k) s t) atTop (𝓝 0) := by
  classical
  obtain ⟨l,r,u,w,eq⟩ := read_loss p s le
  have lim := (h (p.fromCols 1) l u).sub (h (p.fromCols 1) r w)
  rw [sub_zero] at lim
  apply lim.congr
  intro k
  rw [← eq A,← eq B]
  ring

theorem ConvergeSweeps.window (h : ConvergeSweeps A B D)
    (big : Tendsto (fun k => orderAt (D k) v) atTop atTop) (le : t ≤ 0) :
    placeWindow A v p s n t = placeWindow B v p s n t := by
  classical
  obtain ⟨a,b,ha,u,hb,away⟩ := separate_places v n
  have g := h.loss (withScalars p a b) (Windows.twice I s 0 0) le
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique tendsto_const_nhds (g.congr' ?_)
  filter_upwards [big.eventually (eventually_ge_atTop n)] with k hk
  rw [isolate_area A v p (D k) s ha u hb away le hk,
    isolate_area B v p (D k) s ha u hb away le hk]

theorem ranks_from_windows
    (h : ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F))
      (s : J → Label) (n : ℕ) [NeZero n], ∀ᶠ t in 𝓝[<] (0:ℝ),
        placeWindow A v p s n t = placeWindow B v p s n t) :
    ProductRanks A v B := by
  intro J _ m I _ P₀ n _
  let s₀ : J → Label := fun j => ((m j).1,-(m j).2)
  have hit_zero (C : AdelicModel F) : hit(C,s₀,0) = markedBox C m := by
    rw [column_labels]
    simp [s₀]
  have e := tendsto_nhds_unique
    ((place_derivative A v P₀ s₀ (n := n)).congr' (f₂ := fun t =>
      placeWindow B v P₀ s₀ n t / (0-t)) (by
      filter_upwards [h P₀ s₀ n] with w hw
      rw [hw]))
    (place_derivative B v P₀ s₀)
  rw [hit_zero,hit_zero] at e
  exact sub_right_injective (mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0)
    (mul_left_cancel₀ v.normalizedLogNorm_pos.ne' e))

end HeightGeometry.Tower
