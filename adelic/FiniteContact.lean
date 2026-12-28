import TotalEquivalence

/-!
# Total contact on definable graph tests

The contact is finite. It equals the real logarithmic
index that the degree of a presentation uses.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J : Type} [Fintype I] [Fintype J]


variable [DecidableEq I]

theorem presentation_total {S : A.M.Sub I} (E : A.Presentation S) :
    graphCost A E.p E.A.sub = ENNReal.ofReal E.index := by
  have e := ENNReal.ofReal_tsum_of_nonneg E.mul_index_nonneg E.hasSum_index.summable
  rw [E.hasSum_index.tsum_eq] at e
  rw [e,graph_total]
  apply le_antisymm
  · apply iSup_le
    intro k
    exact tsum_le_tsum fun w => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_ciSup (E.hasFiniteIndex w) (k:ℕ)) w.normalizedLogNorm_pos.le)
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have lim (w : HeightOneSpectrum (𝓞 F)) :
      Tendsto (fun j : ℕ => ENNReal.ofReal (w.normalizedLogNorm *
        (A.lattices w).truncatedIndex E.p E.A.sub (j+1))) atTop
        (𝓝 (ENNReal.ofReal (w.normalizedLogNorm * (A.lattices w).index E.p E.A.sub))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_atTop_ciSup ((A.lattices w).truncatedIndex_mono _ _) (E.hasFiniteIndex w)).const_mul
        w.normalizedLogNorm).comp (tendsto_add_atTop_nat 1))
  apply le_of_tendsto' (tendsto_finsetSum s fun w _ => lim w)
  intro j
  exact le_iSup_of_le (⟨j+1,Nat.succ_pos _⟩ : ℕ+) (sum_le_tsum s)

/-- One logarithmic index, with all the prime contributions added. -/
def cost (p : Matrix I J (𝓞 F)) (U : A.M.Sub J) : ℝ :=
  ∑' w : HeightOneSpectrum (𝓞 F), w.normalizedLogNorm * (A.lattices w).index p U

theorem cost_spec (p : Matrix I J (𝓞 F)) {U : A.M.Sub J} (hU : IsDefinableFrom A.steps U) :
    Summable (fun w : HeightOneSpectrum (𝓞 F) =>
      w.normalizedLogNorm * (A.lattices w).index p U) ∧
      0 ≤ cost A p U ∧ graphCost A p U = ENNReal.ofReal (cost A p U) := by
  let E : A.Presentation (U.map (p.mapAlgebraMap F)) := ⟨⟨U,hU⟩,p,1,rfl⟩
  have e : cost A p U = E.index := E.hasSum_index.tsum_eq
  rw [e]
  exact ⟨E.hasSum_index.summable,e ▸ (show 0 ≤ cost A p U from tsum_nonneg E.mul_index_nonneg),
    presentation_total A E⟩

end HeightGeometry.Tower
