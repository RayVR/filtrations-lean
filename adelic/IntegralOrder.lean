import RationalOrder
import GraphContact

/-!
# From rational integers to algebraic integers

A nonzero principal ideal contains its positive norm.
The complementary factor already pays for its own order,
so the bound for a rational integer separates.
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


theorem divisor_kills {a : 𝓞 F} {e : ℕ} (h : divisor a v = e) :
    algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) a ∈ ((P).ballInterval e).annihilator := by
  obtain ⟨k,eq,mem⟩ := exists_divisor_eq a v
  have same : k = e := by exact_mod_cast eq.symm.trans h
  subst k
  exact (A.lattices v).pow_le_annihilator e mem

theorem order_le {a : 𝓞 F} (ha : a ≠ 0) {e : ℕ} (h : divisor a v = e) :
    (e:ℝ) ≤ (L).truncatedIndex d(a) W e := by
  by_cases z : e = 0
  · subst e
    rw [Nat.cast_zero]
    exact (L).truncatedIndex_nonneg _ _ _
  have : NeZero e := ⟨z⟩
  have g := map_step_adicFiltration_le (ι := Unit) («P» := P) e (divisor_kills A v h)
    (-(e:ℝ))
  rw [adic_top e le_rfl,neg_add_cancel,adic_bot e (by norm_num)] at g
  rw [length_image,image_scalar A ha,Reduction.app_top,le_bot_iff.mp g]
  simp [dim_bot]

theorem integral_order_le {a : 𝓞 F} (ha : a ≠ 0) (n : ℕ) :
    (L).truncatedIndex d(a) W n ≤ (divisor a v : ℝ) := by
  let J : Ideal (𝓞 F) := Ideal.span {a}
  let q := Ideal.absNorm J
  have q0 : 0 < q := Nat.pos_of_ne_zero (by
    simpa only [q,ne_eq,Ideal.absNorm_eq_zero_iff,J,Ideal.span_singleton_eq_bot] using ha)
  obtain ⟨b,eq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem J)
  have nonzero : a*b ≠ 0 := by rw [← eq]; exact Nat.cast_ne_zero.mpr q0.ne'
  have b0 : b ≠ 0 := right_ne_zero_of_mul nonzero
  obtain ⟨e,h,_⟩ := exists_divisor_eq b v
  have k := (scalar_add A v ha b0 n e).trans (show (L).truncatedIndex d(a*b) W (n+e) ≤
    (divisor (a*b) v : ℝ) by rw [← eq]; exact integer_bound A v q0 _)
  rw [divisor_mul nonzero,Finsupp.add_apply,NNReal.coe_add,h,NNReal.coe_natCast] at k
  linarith only [k,order_le A v b0 h]

end HeightGeometry.Tower
