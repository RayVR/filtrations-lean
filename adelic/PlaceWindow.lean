import AreaLoss

/-!
# One local measurement from two global sweeps

The same two sweeps work for every denominator of
sufficient depth at the chosen prime. The left derivative
at zero recovers the dimension at precisely that depth.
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
variable [DecidableEq I] {a b : 𝓞 F} {n : ℕ} [NeZero n]
  (ha : a ≠ 0) (u : divisor a v = n) (hb : b ∈ v.asIdeal^n)
  (away : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v →
    (a ≠ 0 ∧ divisor a w = 0) ∨ (b ≠ 0 ∧ divisor b w = 0))

def placeWindow (n : ℕ) [NeZero n] (t : ℝ) : ℝ :=
  ∫ z in t..(0:ℝ), v.normalizedLogNorm *
    (n * (Fintype.card I - dim (((r(n)).app hit(A,s,z)).map p)))

include ha u hb away in
theorem isolate_area (le : t ≤ 0) (depth : n ≤ orderAt d v) :
    areaLoss A (withScalars p a b) d (Windows.twice I s 0 0) t = placeWindow A v p s n t := by
  unfold areaLoss placeWindow
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le le]
  intro z hz
  dsimp only
  rw [free_columns A (I := I) s hz.2]
  exact isolated_length A v p d _ ha u hb away depth

omit [DecidableEq I] in
theorem place_derivative :
    Tendsto (fun t => placeWindow A v p s n t / (0-t)) (𝓝[<] (0:ℝ))
      (𝓝 (v.normalizedLogNorm *
        (n * (Fintype.card I - dim (((r(n)).app hit(A,s,0)).map p))))) := by
  classical
  obtain ⟨a,b,nonzero,w,mem,other⟩ := separate_places v n
  obtain ⟨k,big⟩ := ((grow_at v).eventually (eventually_ge_atTop n)).exists
  have h := loss_derivative A (withScalars p a b) (denominator k) (Windows.twice I s 0 0)
  rw [free_columns A (I := I) s (le_refl (0:ℝ)),
    isolated_length A v p (denominator k) _ nonzero w mem other big] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t lt
  rw [isolate_area A v p _ s nonzero w mem other (show t ≤ (0:ℝ) from le_of_lt lt) big]

end HeightGeometry.Tower
