import IntegralOrder
import LayerDimension

/-!
# A scalar kernel is an adic step

The ideal annihilator gives one inclusion. The
global bound on scalar indices gives the other.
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

theorem scalar_kernel (ha : a ≠ 0) (h : divisor a v = j) (le : j ≤ n) :
    (⊤ : (Q(n)).Sub Unit).infKer d(a) = (Ξ(n)).step (-(j:ℝ)) := by
  have u := map_step_adicFiltration_le (ι := Unit) («P» := P) n
    (divisor_kills A v h) (-(j:ℝ))
  rw [neg_add_cancel,adic_bot n (t := 0) (by norm_num)] at u
  have inside : (Ξ(n)).step (-(j:ℝ)) ≤ (⊤ : (Q(n)).Sub Unit).infKer d(a) :=
    Sub.le_infComap_iff.mpr ⟨le_top,Sub.map_le_iff_mem_hom.mp u⟩
  refine (MetricLattice.eq_of_le_of_val_le inside ?_).symm
  have upper := integral_order_le A v ha n
  rw [length_image,image_scalar A ha,Reduction.app_top,dim_top,Fintype.card_unit,Nat.cast_one,
    h,NNReal.coe_natCast] at upper
  have dlen := adic_length (O := 𝓞 F) («P» := P) (I := Unit) (Nat.sub_le n j)
  rw [Nat.cast_sub le,show -(n:ℝ) + (n-j:ℝ) = -(j:ℝ) by ring,Fintype.card_unit,
    Nat.cast_one] at dlen
  have b := dim_map_add_dim_infKer d(a) (⊤ : (Q(n)).Sub Unit)
  rw [dim_top,Fintype.card_unit,Nat.cast_one] at b
  change dim ((⊤ : (Q(n)).Sub Unit).infKer d(a)) ≤ dim ((Ξ(n)).step (-(j:ℝ)))
  apply le_of_mul_le_mul_left _ (by exact_mod_cast NeZero.pos n : (0:ℝ) < n)
  linarith only [dlen,upper,congrArg ((n:ℝ) * ·) b]

theorem product_kernel {O : Type} [CommRing O] (M : RankModule O)
    (I : Type) [Fintype I] [DecidableEq I] (u : O) :
    (⊤ : M.Sub I).infKer (u • (1 : Matrix I I O)) =
      ((⊤ : M.Sub Unit).infKer (u • (1 : Matrix Unit Unit O))).pow I := by
  apply Sub.ext
  intro x
  simp only [Sub.pow,Sub.mem_box,Sub.mem_toSubmodule,Sub.mem_infKer,Sub.mem_top,true_and,
    _root_.map_smul,LinearMap.smul_apply,onTuples_one]
  exact ⟨fun e i => funext fun _ => congrFun e i,fun h => funext fun i => congrFun (h i) ()⟩

theorem power_kernel (I : Type) [Fintype I] [DecidableEq I]
    (ha : a ≠ 0) (h : divisor a v = j) (le : j ≤ n) :
    (⊤ : (Q(n)).Sub I).infKer (a • (1 : Matrix I I (𝓞 F))) =
      (adicFiltration (𝓞 F) I P n).step (-(j:ℝ)) := by
  rw [product_kernel,scalar_kernel A v ha h le,adicFiltration_eq_pow (ι := I)]
  rfl

end HeightGeometry.Tower
