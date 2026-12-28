import IntegralOrder

/-!
# Integral elements of any prescribed order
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


theorem order_one : ∃ a : 𝓞 F, a ≠ 0 ∧ divisor a v = 1 := by
  obtain ⟨a,p⟩ := v.intValuation_exists_uniformizer
  have ha : a ≠ 0 := by
    intro e
    rw [e,_root_.map_zero] at p
    exact WithZero.exp_ne_zero p.symm
  refine ⟨a,ha,?_⟩
  have ne : (algebraMap (𝓞 F) F a) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have u := v.valuation_eq_exp_neg_ord ne
  rw [v.valuation_of_algebraMap,p] at u
  have eq : v.ord (algebraMap (𝓞 F) F a) = 1 :=
    neg_injective (WithZero.exp_injective u).symm
  apply NNReal.eq
  change (v.ord (algebraMap (𝓞 F) F a) : ℝ) = (1:ℝ)
  rw [eq,Int.cast_one]

theorem positive_order (j : ℕ) : ∃ a : 𝓞 F, a ≠ 0 ∧ divisor a v = j := by
  obtain ⟨a,ha,h⟩ := order_one v
  refine ⟨a^j,pow_ne_zero j ha,?_⟩
  induction j with
  | zero =>
    rw [pow_zero,Nat.cast_zero]
    apply NNReal.eq
    change (v.ord (algebraMap (𝓞 F) F 1) : ℝ) = (0:ℝ)
    simp [HeightOneSpectrum.ord]
  | succ j ih =>
    rw [pow_succ,divisor_mul (mul_ne_zero (pow_ne_zero j ha) ha),Finsupp.add_apply,ih,h,
      Nat.cast_succ]

end HeightGeometry.Tower
