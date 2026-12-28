import BinaryInversion

/-!
# Two shifts determine all modular image ranks

Zero thresholds are approached from below. This step keeps the
whole closed level of any atom in the distribution.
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
local notation "full" => (Real.log d * Fintype.card I)
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (Windows.input (AdelicModel.toGaussianModel A) s) t)
variable (B : AdelicModel F) (m : J → Mark)

local notation "τ(" t "," x "," y ")" =>
  (ite (0 < (t:ℝ)) (x*t) (y*t))
local notation "columns(" A "," m "," x "," y ")" =>
  (fun j => mark A (Prod.fst (m j),τ((Prod.snd (m j)),x,y)))
local notation "R(" A "," m "," x "," y ")" =>
  (modularRank A p d (Sub.box columns(A,m,x,y)))

variable (a b : ℝ)
local notation "S(" A "," m ")" => (signedLoss A p d m)
local notation "x₀(" a "," t ")" => (a*t)
local notation "y₀(" b "," t ")" => (b*(1-t))

local notation "in₀(" A "," w ")" => (Windows.input (AdelicModel.toGaussianModel A) w)
local notation "loss(" A "," s ")" =>
  (∫ t in (0:ℝ)..1, full - modularRank A p d hit(A,s,t))
local notation "pair₀" => ((J ⊕ I) ⊕ I)
variable [DecidableEq I]
local notation "ref₀" => (Matrix.fromCols (Matrix.fromCols p 1) 1)
local notation "q₀(" A "," g "," z ")" => (arithmeticSweep A ref₀ d g z)
variable (same : ∀ (g : (J ⊕ I) ⊕ I → LocalPerm) (z : (J ⊕ I) ⊕ I → (Site →₀ ℝ) × ℝ),
  (∀ j, (z j).2 = 0 ∨ (z j).2 = 1) →
  arithmeticSweep A ((p.fromCols 1).fromCols 1) d g z =
    arithmeticSweep B ((p.fromCols 1).fromCols 1) d g z)

omit [DecidableEq I] in
theorem marked_limit :
    Tendsto (fun t : ℝ => modularRank A p d
      (markedBox A (fun j => ((m j).1,if (m j).2 = 0 then t else (m j).2))))
      (𝓝[<] 0) (𝓝 (modularRank A p d (markedBox A m))) := by
  refine (modular_lipschitz A p d).continuous.continuousAt.tendsto.comp
    (continuous_box.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun j => ?_))
  by_cases e : (m j).2 = 0
  · simp only [mark,e,ite_true]
    exact RealFiltration.continuousWithinAt_step _ 0
  simp only [mark,ite_eq_right e]
  exact tendsto_const_nhds

include same in
theorem binary_images :
    modularRank A p d (markedBox A m) = modularRank B p d (markedBox B m) := by
  refine tendsto_nhds_unique ((marked_limit A p d m).congr' ?_) (marked_limit B p d m)
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply binary_at_nonzero A p d B _ same
  intro j
  dsimp only
  split
  · exact (show t < 0 from ht).ne
  assumption

end HeightGeometry.Tower
