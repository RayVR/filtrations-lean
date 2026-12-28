import PrimeDeficit
import IsolatePlace

/-!
# A total contact for a pair of subspaces

Subtract the intersection over the field at each place.
Take the supremum of the weighted sums over all positive
depths. The value may be infinite for arbitrary subspaces.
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


def totalContact (S T : A.M.Sub I) : ℝ≥0∞ :=
  ⨆ k : ℕ+, ∑' w : HeightOneSpectrum (𝓞 F), ENNReal.ofReal
    (w.normalizedLogNorm * excess (A.lattices w).toIntegralStructure S T k)

variable [DecidableEq I] (p : Matrix I J (𝓞 F)) (U : A.M.Sub J)

def graphCost : ℝ≥0∞ :=
  totalContact A (U.directSum (⊥ : A.M.Sub I))
    ((⊤ : A.M.Sub (J ⊕ I)).infKer ((p.mapAlgebraMap F).fromCols 1))

theorem graph_total :
    graphCost A p U = ⨆ k : ℕ+, ∑' w : HeightOneSpectrum (𝓞 F), ENNReal.ofReal
      (w.normalizedLogNorm * (A.lattices w).truncatedIndex p U k) := by
  simp only [graphCost,totalContact,graph_index]

theorem isolated_term {a b : 𝓞 F} (ha : a ≠ 0)
    (away : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v →
      (a ≠ 0 ∧ divisor a w = 0) ∨ (b ≠ 0 ∧ divisor b w = 0)) (k : ℕ+) :
    (∑' w : HeightOneSpectrum (𝓞 F), ENNReal.ofReal (w.normalizedLogNorm *
      (A.lattices w).truncatedIndex (withScalars p a b) (withSpaces A I U) k)) =
    ENNReal.ofReal (v.normalizedLogNorm *
      (A.lattices v).truncatedIndex (withScalars p a b) (withSpaces A I U) k) := by
  apply tsum_eq_single v
  intro w hw
  have z := away_from_place A w p U (m := k) ha (away w hw)
  rw [z,mul_zero,ENNReal.ofReal_zero]

theorem isolated_total {a b : 𝓞 F} {n : ℕ} [NeZero n] (ha : a ≠ 0) (u : divisor a v = n)
    (hb : b ∈ v.asIdeal^n)
    (away : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v →
      (a ≠ 0 ∧ divisor a w = 0) ∨ (b ≠ 0 ∧ divisor b w = 0)) :
    graphCost A (withScalars p a b) (withSpaces A I U) = ENNReal.ofReal
      (v.normalizedLogNorm * ((A.lattices v).truncatedIndex p U n +
        n * (Fintype.card I - dim (U.map (p.mapAlgebraMap F))))) := by
  rw [graph_total]
  simp only [isolated_term A v p U ha away]
  apply le_antisymm
  · apply iSup_le
    intro k
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ v.normalizedLogNorm_pos.le
    exact ((A.lattices v).truncatedIndex_mono _ _ (show (k:ℕ) ≤ n+k by omega)).trans_eq
      (at_place A v p U ha u hb (show n ≤ n+k by omega))
  have h := at_place A v p U ha u hb le_rfl
  refine le_iSup_of_le (⟨n,NeZero.pos n⟩ : ℕ+) ?_
  exact le_of_eq (congrArg (fun z => ENNReal.ofReal (v.normalizedLogNorm * z)) h.symm)

end HeightGeometry.Tower
