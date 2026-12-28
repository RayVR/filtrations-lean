import ProductLower
import SeparateBounds

/-!
# Exact height of the join from a single test

Each summand has a reference of height zero and a divisor
that detects every height bound. The join of the references
and the product of the divisors do the same for the sum.
The supports can move and the divisors may share primes.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open IsDedekindDomain Finset
open scoped House
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))
open MetricLattice CompleteMetricLattice
open Multiplicity (represents_indicators)
local notation "pt(" G ")" => (ofFamily U (fun k => indicator (G k)) : X)
local notation "join(" G "," s ")" => (ofFamily U
  (fun k => indicator (Finset.sup s (fun i => G i k))) : X)
variable {ι : Type} [Fintype ι] {m : ι → ℕ → ℕ}
  (hm : ∀ i k, 0 < m i k)
local notation "D" => (fun k => ∏ i, m i k)
local notation "S(" k ")" => (H(k) + Real.log (D k))
local notation "L" => (heightShare D)
variable {A B Y Z : ι → ℕ → X.M.Sub Unit}
  (hy : ∀ i k, Y i k ≤ A i k) (hz : ∀ i k, Z i k ≤ A i k)
  (rest : ∀ i j, i ≠ j → ∀ k, A j k ≤ B i k)
local notation "cost(" i ")" => (BusemannPairing.excess (movingDivisor X (m i)) pt(Y i) pt(Z i))
local notation "R" => (BusemannPairing.excess (movingDivisor X D) join(Y,univ) join(Z,univ))
include hm hy hz rest

theorem product_exact
    (ha : ∀ i, HeightLE pt(A i) 0) (hb : ∀ i, HeightLE pt(B i) 0)
    (sep : ∀ i, ⟪pt(A i),pt(B i)⟫ = 0)
    (anchor : ∀ i, HeightLE pt(Z i) 0)
    (exactTest : ∀ i b, HeightLE pt(Y i) b ↔
      (1-heightShare (m i)) * cost(i) ≤ heightShare (m i) * b) (b : ℝ) :
    (HeightLE join(Y,univ) b ↔ (1-L) * R ≤ L*b) ∧
    (HeightLE join(Y,univ) b ↔
      ∃ c : ι → ℝ, (∀ i, HeightLE pt(Y i) (c i)) ∧ ∑ i, c i ≤ b) := by
  have free := indicator_sum_free (X := X) (Z := Z) anchor univ
  have test (h : HeightLE join(Y,univ) b) : (1-L) * R ≤ L * b :=
    zero_reference D (product_positive hm) h free
  have separate (le : (1-L) * R ≤ L * b) :
      ∃ c : ι → ℝ, (∀ i, HeightLE pt(Y i) (c i)) ∧ ∑ i, c i ≤ b := by
    obtain ⟨r,nn,sum,rate,matchRate⟩ := product_shares hm
    have low := (product_lower hm hy hz rest ha hb sep rate).trans le
    have nn' (i : ι) : 0 ≤ cost(i) :=
      sub_nonneg.mpr ((movingDivisor X (m i)).inner_le _ _)
    have nonzero (i : ι) (zero : heightShare (m i) = 0) : cost(i) ≠ 0 := by
      intro eq
      have neg := (exactTest i (-1)).mpr (by rw [zero,eq,mul_zero,zero_mul])
      have pos := (lipschitzHeight_nonneg.trans (neg 0))
      norm_num at pos
    obtain ⟨c,ok,add⟩ := separate_bounds (share_limit D (product_positive hm)).1.1
      nn nn' sum matchRate nonzero low
    exact ⟨c,fun i => (exactTest i _).mpr (ok i),add⟩
  have total (ex : ∃ c : ι → ℝ, (∀ i, HeightLE pt(Y i) (c i)) ∧ ∑ i, c i ≤ b) :
      HeightLE join(Y,univ) b := by
    obtain ⟨c,each,le⟩ := ex
    exact (indicator_sum_height (X := X) (Y := Y) each univ).mono le_rfl le
  exact ⟨⟨test,total ∘ separate⟩,⟨separate ∘ test,total⟩⟩

end JetGeometry
