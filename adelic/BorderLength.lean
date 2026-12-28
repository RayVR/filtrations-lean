import ScaleLength

/-!
# Local length after scaling the nonidentity columns

In the reduction, the intersection of d(X + T) with T is dT.
Indeed it contains dT, and all its elements lie in the adic
layer that cuts out dT. Modularity gives the length.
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
local notation "X₀" => (Sub.directSum U T)
local notation "mulI" => (δ • (1 : Matrix I I (𝓞 F)))

theorem border_depth {m : ℕ} [NeZero m] (h : orderAt d v ≤ m) :
    m * dim (((r(m)).app X₀).map bdr(δ • p)) =
      m * dim (((r(m)).app X₀).map (δ • bdr(p))) + orderAt d v * dim T := by
  have nz : δ ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
  let X := ((r(m)).app U).map (δ • p)
  let Y := (r(m)).app T
  let Z := (adicFiltration (𝓞 F) I P m).step (-(m:ℝ) + orderAt d v)
  have l : X ≤ Z := by
    have u := Sub.map_mono mulI (le_top (a := ((r(m)).app U).map p))
    rw [Sub.map_map,Matrix.smul_mul,Matrix.one_mul,scalar_ball A v nz (order_eq v d) h] at u
    exact u
  have e : (X ⊔ (Y ⊓ Z)) ⊓ Y = Y ⊓ Z :=
    le_antisymm (le_inf inf_le_right (inf_le_left.trans (sup_le l inf_le_right)))
      (le_inf le_sup_right inf_le_left)
  have k : dim ((X ⊔ (Y ⊓ Z)) ⊔ Y) + dim ((X ⊔ (Y ⊓ Z)) ⊓ Y) =
      dim (X ⊔ (Y ⊓ Z)) + dim Y := val_sup_add_val_inf _ _
  rw [e,sup_assoc,sup_eq_right.mpr (inf_le_left : Y ⊓ Z ≤ Y)] at k
  have sz : (m:ℝ) * dim (Y ⊓ Z) = (m - (orderAt d v:ℝ)) * dim T := layer_length L T h
  have r : dim Y = dim T := (r(m)).dim_app _
  have j : δ • bdr(p) = (δ • p).fromCols mulI := by
    ext i t
    cases t <;> rfl
  rw [j,reduced_sum,reduced_sum,Sub.map_one,scalar_layer A v nz (order_eq v d) h T]
  change (m:ℝ) * dim (X ⊔ Y) = m * dim (X ⊔ (Y ⊓ Z)) + orderAt d v * dim T
  rw [r] at k
  linarith only [congrArg ((m:ℝ)*·) k,sz]

theorem border_length :
    imageLength A v bdr(δ • p) (c*d) X₀ =
      imageLength A v bdr(p) c X₀ + orderAt d v * dim T := by
  rw [← scale_length A v bdr(p) d X₀ c]
  have l : orderAt d v ≤ orderAt (c*d) v := by rw [order_mul]; omega
  unfold imageLength
  by_cases e : orderAt (c*d) v = 0
  · simp [e,show orderAt d v = 0 by omega]
  let : NeZero (orderAt (c*d) v) := ⟨e⟩
  rw [dite_eq_right e,dite_eq_right e]
  exact border_depth A v p d U T l

end HeightGeometry.Tower
