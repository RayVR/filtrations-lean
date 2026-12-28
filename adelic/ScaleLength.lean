import CapProducts
import ModularMetric

/-!
# A change of modulus with identity columns

Compare the matrix [d p, I] modulo c d with [p, I] modulo c.
The first image contains the scaled second image. Only the
unscaled identity columns add length.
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
variable [DecidableEq I] (T : A.M.Sub I) (c : ℕ+)
local notation "bdr(" p ")" => (Matrix.fromCols p (1 : Matrix I I (𝓞 F)))
local notation "ref" => (Sub.directSum U T)
local notation "mulI" => (δ • (1 : Matrix I I (𝓞 F)))

omit [DecidableEq I] in
theorem scale_length :
    imageLength A v (δ • p) (c*d) U = imageLength A v p c U := by
  classical
  have nz : δ ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
  let len (q : Matrix I J (𝓞 F)) (n : ℕ) :=
    if e : n = 0 then (0:ℝ) else
      let : NeZero n := ⟨e⟩
      n * dim (((r(n)).app U).map q)
  change len (δ • p) (orderAt (c*d) v) = len p (orderAt c v)
  rw [order_mul]
  by_cases e : orderAt c v = 0
  · rw [e,zero_add]
    unfold len
    rw [dite_eq_left (rfl : (0:ℕ) = 0)]
    split
    · rfl
    rename_i h
    let : NeZero (orderAt d v) := ⟨h⟩
    dsimp only
    have k := scalar_ball A v (I := I) nz (order_eq v d) (le_refl _)
    have l := Sub.map_mono mulI (le_top (a := (((r(orderAt d v))).app U).map p))
    rw [k,adic_bot _ (by linarith)] at l
    rw [show δ • p = mulI * p by simp [Matrix.smul_mul],← Sub.map_map,
      le_bot_iff.mp l,dim_bot,mul_zero]
  have r : orderAt c v + orderAt d v ≠ 0 := by omega
  let : NeZero (orderAt c v) := ⟨e⟩
  unfold len
  rw [dite_eq_right r,dite_eq_right e]
  exact scaled_rank A v nz (order_eq v d) p U

end HeightGeometry.Tower
