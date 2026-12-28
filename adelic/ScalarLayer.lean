import ScalarKernel
import OrderElements

/-!
# The scalar of order j gives the j-th layer

The image of every reduced subspace under a scalar of
order j is its intersection with the ball of order j.
The scalar kernel and the two lengths fix the image.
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

variable {n j : ℕ} [NeZero n] {a : 𝓞 F}
local notation "Q(" k ")" => (adicQuotient (𝓞 F) P k)
local notation "Ξ(" k ")" => (adicFiltration (𝓞 F) Unit P k)


variable {I : Type} [Fintype I] [DecidableEq I]

theorem scalar_layer (ha : a ≠ 0) (h : divisor a v = j) (le : j ≤ n)
    (S : A.M.Sub I) :
    (((L).reduction n).app S).map (a • (1 : Matrix I I (𝓞 F))) =
      ((L).reduction n).app S ⊓ (adicFiltration (𝓞 F) I P n).step (-(n:ℝ)+j) := by
  let X := ((L).reduction n).app S
  let c := a • (1 : Matrix I I (𝓞 F))
  have inside : X.map c ≤ X := Sub.map_le_iff_mem_hom.mpr
    (Submodule.smul_mem _ a ((Q(n)).one_mem _))
  have u := map_step_adicFiltration_le (ι := I) («P» := P) n (divisor_kills A v h)
    (-(n:ℝ))
  rw [adic_top n le_rfl] at u
  have d := (Sub.map_mono c (show X ≤ ⊤ from le_top)).trans u
  apply MetricLattice.eq_of_le_of_val_le (le_inf inside d)
  have e := dim_map_add_dim_infKer c X
  rw [← meet_kernel,power_kernel A v I ha h le,show dim X = dim S from
    ((L).reduction n).dim_app S] at e
  have k := layer_length L S (Nat.sub_le n j)
  rw [Nat.cast_sub le,show -(n:ℝ) + (n-j:ℝ) = -(j:ℝ) by ring] at k
  have f := layer_length L S le
  change dim (X ⊓ (adicFiltration (𝓞 F) I P n).step (-(n:ℝ)+j)) ≤ dim (X.map c)
  apply le_of_mul_le_mul_left _ (by exact_mod_cast NeZero.pos n : (0:ℝ) < n)
  unfold X at e ⊢
  linarith only [f,k,congrArg ((n:ℝ) * ·) e]

end HeightGeometry.Tower
