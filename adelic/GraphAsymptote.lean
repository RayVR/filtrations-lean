import CapLimit

/-!
# The slope and constant term of graph degrees

For a fixed integral matrix p, let d run through the
factorials. The degree drop for the graph of p / d
has slope the generic image rank in log d. The negative
of its constant term is the full arithmetic index.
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

variable {I J : Type} [Fintype I] [Fintype J]

variable {H : Type} [Fintype H] {U : A.M.Sub J}
open AdelicModel Tensor
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)

variable [DecidableEq J] (p : Matrix I J (𝓞 F)) (d : ℕ+)
local notation "b(" a ")" => (a • (1 : Matrix J J (𝓞 F)))
local notation "π₀" => (Matrix.fromCols (0 : Matrix J I (𝓞 F)) (1 : Matrix J J (𝓞 F)))

omit [DecidableEq J] in
theorem eventually_fits :
    ∀ᶠ j : ℕ in atTop, ∀ i, mass (p i) ≤ (denominator j:ℝ) :=
  eventually_all.mpr fun i => grow.eventually (eventually_ge_atTop (mass (p i)))

theorem graph_constant (h : IsDefinableFrom A.steps U) :
    Tendsto (fun j => Real.log (denominator j) * dim (U.map K(p)) -
      graphDrop A p (denominator j) U) atTop (𝓝 (cost A p U)) := by
  apply (cap_limit A p h denominator (fun w => grow_at w)).congr'
  filter_upwards [eventually_fits p] with j hj
  rw [graph_expansion A p _ U h hj,sub_sub_cancel]

theorem graph_slope (h : IsDefinableFrom A.steps U) :
    Tendsto (fun j => graphDrop A p (denominator j) U / Real.log (denominator j))
      atTop (𝓝 (dim (U.map K(p)))) := by
  have lt := Real.tendsto_log_atTop.comp grow
  have t := (graph_constant A p h).div_atTop lt
  have r := (tendsto_const_nhds (x := dim (U.map K(p)))).sub t
  rw [sub_zero] at r
  apply r.congr'
  filter_upwards [lt.eventually (eventually_gt_atTop 0)] with j hj
  have nz : Real.log (denominator j) ≠ 0 := hj.ne'
  simp only [Function.comp_apply,sub_div,mul_div_cancel_left₀ _ nz,sub_sub_cancel]

end HeightGeometry.Tower
