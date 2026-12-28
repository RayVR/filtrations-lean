import PaddedKernel

/-!
# The finite loss from a projection

The projection onto the first coordinates covers
the generic image. Its index at depth n is exactly
the growth of the original index from k to n+k.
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
  {n : ℕ} [NeZero n] {k : ℕ} {a : 𝓞 F}
local notation "m" => (n+k:ℕ)
local notation "r(" j ")" => (reduction L j)
local notation "b(" I ")" => (RealFiltration.step (adicFiltration (𝓞 F) I P m) (-(m:ℝ)+n))

variable [DecidableEq I] (p : Matrix I J (𝓞 F)) (U : A.M.Sub J)
local notation "D" => (Sub.directSum (⊤ : A.M.Sub I) U)
local notation "c(" a ")" => (a • (1 : Matrix I I (𝓞 F)))
local notation "g(" a ")" => (Matrix.fromCols c(a) p)
local notation "pr" => (Matrix.fromCols (1 : Matrix I I (𝓞 F)) (0 : Matrix I J (𝓞 F)))


theorem projected_kernel (ha : a ≠ 0) (u : divisor a v = k) :
    (((r(m)).app D).infKer g(a)).map (a • pr) =
      (adicFiltration (𝓞 F) I P m).step (-(m:ℝ)+k) ⊓
        (((r(m)).app U).map p) := by
  have e := Sub.map_infKer_directSum (⊤ : (adicQuotient (𝓞 F) P m).Sub I)
    c(a) 1 ((r(m)).app U) p
  rw [one_mul,Sub.infComap_one,scalar_ball A v ha u (Nat.le_add_left k n)] at e
  have q : a • pr = (c(a)).fromCols (0 : Matrix I J (𝓞 F)) := by
    ext i j
    cases j <;> simp
  have z : (r(m)).app D =
      (⊤ : (adicQuotient (𝓞 F) P m).Sub I).directSum ((r(m)).app U) :=
    ((r(m)).isLax.map_directSum _ _).trans (by rw [Reduction.app_top])
  rw [z,q]
  exact e

theorem projected_length [NeZero k] (ha : a ≠ 0) (u : divisor a v = k) :
    (m:ℝ) * dim ((((r(m)).app D).infKer g(a)).map (a • pr)) =
      n * dim (U.map (p.mapAlgebraMap F)) -
        ((L).truncatedIndex p U m - (L).truncatedIndex p U k) := by
  rw [projected_kernel A v p U ha u]
  let X := ((r(m)).app U).map p
  let Y := (adicFiltration (𝓞 F) I P m).step (-(m:ℝ)+k)
  have mod : dim (X ⊔ Y) + dim (Y ⊓ X) = dim X + dim Y := by
    rw [inf_comm]
    exact val_sup_add_val_inf X Y
  have d := deficit_cap L p U (Nat.le_add_left k n)
  have f := adic_length (O := 𝓞 F) («P» := P) (I := I) (Nat.le_add_left k n)
  have e := length_image L p U m
  unfold X Y at mod
  have w := congrArg ((m:ℝ)*·) mod
  push_cast at d f e w ⊢
  linarith only [d,f,e,w]

theorem projected_index [NeZero k] (ha : a ≠ 0) (u : divisor a v = k) :
    (L).truncatedIndex pr ((D).infKer ((g(a)).mapAlgebraMap F)) n =
      (L).truncatedIndex p U m - (L).truncatedIndex p U k := by
  have h := kernel_estimate A v (n := n) ha u g(a) D pr
  rw [padded_index A v p U ha u (Nat.le_add_left k n),
    padded_index A v p U ha u le_rfl,sub_self,mem_Icc] at h
  have e := le_antisymm h.2 h.1
  rw [projected_length A v p U ha u] at e
  rw [length_image,solve_field A p U ha]
  linarith only [e]

end HeightGeometry.Tower
