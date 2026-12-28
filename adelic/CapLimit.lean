import GraphExpansion

/-!
# The constant term along growing denominators

At each prime let the orders tend to infinity.
The total capped cost converges to the full cost by
dominated convergence. Factorials give one such sequence.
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

def denominator (j : ℕ) : ℕ+ := ⟨j.factorial,Nat.factorial_pos _⟩

theorem grow : Tendsto (fun j => (denominator j:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (show Tendsto Nat.factorial atTop atTop from
    tendsto_atTop_mono Nat.self_le_factorial tendsto_id)

theorem grow_at : Tendsto (fun j => orderAt (denominator j) v) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  obtain ⟨a,ha,h⟩ := positive_order v n
  let D : Ideal (𝓞 F) := Ideal.span {a}
  have pos : 0 < Ideal.absNorm D := Nat.pos_of_ne_zero (by
    simpa only [ne_eq,Ideal.absNorm_eq_zero_iff,D,Ideal.span_singleton_eq_bot] using ha)
  obtain ⟨b,eq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem D)
  filter_upwards [eventually_ge_atTop (Ideal.absNorm D)] with j hj
  obtain ⟨r,hr⟩ := Nat.dvd_factorial pos hj
  have e : (denominator j : 𝓞 F) = a * (b * r) := by
    change (j.factorial : 𝓞 F) = _
    rw [hr,Nat.cast_mul,eq,mul_assoc]
  have nz : a * (b * r) ≠ 0 := by
    rw [← e]
    exact Nat.cast_ne_zero.mpr (denominator j).pos.ne'
  have u : (n:ℝ≥0) ≤ orderAt (denominator j) v := by
    rw [← order_eq,e,divisor_mul nz,Finsupp.add_apply,h]
    exact le_self_add
  exact_mod_cast u

theorem cap_limit (p : Matrix I J (𝓞 F)) (h : IsDefinableFrom A.steps U)
    (D : ℕ → ℕ+) (large : ∀ w : HeightOneSpectrum (𝓞 F),
      Tendsto (fun j => orderAt (D j) w) atTop atTop) :
    Tendsto (fun j => cappedCost A p (D j) U) atTop (𝓝 (cost A p U)) := by
  classical
  unfold cappedCost cost
  apply tendsto_tsum_of_dominated_convergence (cost_spec A p h).1
  · intro w
    exact ((tendsto_atTop_ciSup ((A.lattices w).truncatedIndex_mono p U)
      (finite_on A w p h)).comp (large w)).const_mul w.normalizedLogNorm
  refine Eventually.of_forall fun j w => ?_
  rw [Real.norm_of_nonneg (mul_nonneg w.normalizedLogNorm_pos.le
    ((A.lattices w).truncatedIndex_nonneg ..))]
  exact mul_le_mul_of_nonneg_left (le_ciSup (finite_on A w p h) _) w.normalizedLogNorm_pos.le

end HeightGeometry.Tower
