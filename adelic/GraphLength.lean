import GraphDegree

/-!
# A graph measures the rank modulo its denominator

At a prime with order n on d, take any precision n+k.
The kernel of d on the reduction of U is exactly the
image of multiplication by a scalar of order k. Its
image under p has the same length as p modulo order n.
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
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
variable {n k : ℕ} (U : A.M.Sub J)

omit [DecidableEq J] in
theorem vertical_rank {O : Type} [CommRing O] {M : RankModule O}
    (X : M.Sub J) (f : Matrix I J O) (g : Matrix H J O) :
    dim (X.map (f.fromRows g)) = dim (X.map g) + dim ((X.infKer g).map f) := by
  have k : X.infKer (f.fromRows g) = (X.infKer g).infKer f := by
    apply Sub.ext
    intro x
    simp only [Sub.infKer_fromRows,Sub.mem_infKer]
    tauto
  have a := dim_map_add_dim_infKer (f.fromRows g) X
  rw [k] at a
  linarith only [a,dim_map_add_dim_infKer g X,dim_map_add_dim_infKer f (X.infKer g)]

theorem denominator_image [NeZero n] (e : divisor δ v = n) (k : ℕ) :
    ((n+k:ℕ):ℝ) * dim ((((r(n+k)).app U).infKer b(δ)).map p) =
      n * dim (((r(n)).app U).map p) := by
  obtain ⟨a,ha,ea⟩ := positive_order v k
  have ne : δ ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
  have z : -(n:ℝ) = -((n+k:ℕ):ℝ)+k := by push_cast; ring
  rw [← meet_kernel,power_kernel A v J ne e (Nat.le_add_right n k),z,
    ← scalar_layer A v ha ea (Nat.le_add_left k n),Sub.map_map,Matrix.mul_smul,Matrix.mul_one]
  exact scaled_rank A v ha ea p U

theorem graph_length [NeZero n] (e : divisor δ v = n) (k : ℕ) :
    (L).truncatedIndex (graphMatrix p d) U (n+k) - (L).truncatedIndex p U n =
      n * (dim U - dim (U.map K(p))) := by
  have ne : δ ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
  have s := scalar_length A v ne e U (Nat.le_add_right n k)
  rw [length_image,scalar_on A ne] at s
  rw [length_image,(graph_injections A p d U).2.2,length_image,graphMatrix,vertical_rank]
  linarith only [s,denominator_image A v p d U e k]

omit [DecidableEq J] in
theorem zero_length : (L).truncatedIndex p U 0 = 0 := by
  apply le_antisymm _ ((L).truncatedIndex_nonneg _ _ _)
  rw [truncatedIndex]
  apply sub_nonpos.mpr
  apply le_trans _ (val_mono (Sub.right_le_mapSup ..))
  simp [(L).val_lattice,val_ball]

theorem graph_unit (e : divisor δ v = 0) : (L).index (graphMatrix p d) U = 0 := by
  apply le_antisymm _ (Real.iSup_nonneg ((L).truncatedIndex_nonneg _ _))
  apply ciSup_le
  intro m
  apply ((L).truncatedIndex_mono _ _ (Nat.le_succ m)).trans
  have ne : δ ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
  have z := scalar_length A v ne (n := 0) (by simpa using e) U (Nat.zero_le (m+1))
  rw [length_image,scalar_on A ne,Nat.cast_zero,zero_mul] at z
  rw [length_image,(graph_injections A p d U).2.2,graphMatrix,vertical_rank]
  have h : 0 ≤ dim ((((r(m+1)).app U).infKer b(δ)).map p) :=
    dim_bot.symm.le.trans (dim_mono bot_le)
  linarith only [z,mul_nonneg (Nat.cast_nonneg (α := ℝ) (m+1)) h]

end HeightGeometry.Tower
