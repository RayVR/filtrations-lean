import SweepGain

/-!
# The limit with one fixed factor

For each fixed factor b, the gain converges to the
loss at b. That fixed loss also dominates the integral
for every other factor. No bound on the total loss
over all places and depths is necessary.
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
variable (b c : ℕ+)
local notation "defect(" d "," t ")" => (Real.log d * gen(t) - score(d,t))
local notation "D(" k ")" => (sweepDeficit A p k g z)
local notation "E(" b "," c ")" => (sweepGain A p g z b c)
variable (Z : ℕ → ℕ+) (big : ∀ v : HeightOneSpectrum (𝓞 F),
  Tendsto (fun j => orderAt (Z j) v) atTop atTop)

include onto big

theorem gain_limit : Tendsto (fun j => E(b,Z j)) atTop (𝓝 D(b)) := by
  let f (k : ℕ+) (t : ℝ) := defect(k,t)
  have i (k : ℕ+) : Integrable (f k) := (deficit_integral A p k g z onto).1
  have h (k : ℕ+) : Integrable (fun t => f b t + f k t - f (k*b) t) :=
    ((i b).add (i k)).sub (i (k*b))
  have l : Tendsto (fun j => ∫ t, f b t + f (Z j) t - f (Z j * b) t) atTop (𝓝 (∫ t, f b t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (f b)
      (Eventually.of_forall fun j => (h (Z j)).aestronglyMeasurable) ?_ (i b) ?_
    · refine Eventually.of_forall fun j => Eventually.of_forall fun t => ?_
      dsimp only [f]
      simp only [cut_loss A p _ g z onto]
      rw [Real.norm_of_nonneg]
      · linarith only [cap_grows A p X(t) (Z j) b (marked_input A _ _),
          cap_grows A p Y(t) (Z j) b (marked_input A _ _)]
      linarith only [cap_subadd A p X(t) (Z j) b (marked_input A _ _),
        cap_subadd A p Y(t) (Z j) b (marked_input A _ _)]
    refine Eventually.of_forall fun t => ?_
    have u (K : ℕ → ℕ+) (e : ∀ w : HeightOneSpectrum (𝓞 F),
        Tendsto (fun j => orderAt (K j) w) atTop atTop) :
        Tendsto (fun j => f (K j) t) atTop (𝓝 (cost A p X(t) + cost A p Y(t))) := by
      simp only [f,cut_loss A p _ g z onto]
      exact (cap_limit A p (marked_input A _ _) K e).add
        (cap_limit A p (marked_input A _ _) K e)
    have more (w : HeightOneSpectrum (𝓞 F)) :
        Tendsto (fun j => orderAt (Z j*b) w) atTop atTop :=
      tendsto_atTop_mono (fun j => by rw [order_mul]; exact Nat.le_add_right _ _) (big w)
    have r := ((tendsto_const_nhds (x := f b t)).add (u Z big)).sub (u _ more)
    rw [add_sub_cancel_right] at r
    exact r
  unfold f at l
  rw [← (deficit_integral A p b g z onto).2] at l
  apply l.congr
  intro j
  rw [gain_eq,mul_comm b]
  erw [integral_sub ((i b).add (i (Z j))) (i (Z j*b))]
  simp only [Pi.add_apply,integral_add (i b) (i (Z j))]
  simp only [f,(deficit_integral A p _ g z onto).2]

end HeightGeometry.Tower
