import IndicatorHeights
import ProductShares

/-!
# Different local tests with a common normalization

Multiply the divisors before the limit. The separate
excesses retain their shares of the common logarithm.
The supports may vary at each stage.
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
theorem support_error_limit {ι : Type} [Fintype ι] {A B : ι → ℕ → X.M.Sub Unit}
    (ha : ∀ i, HeightLE pt(A i) 0) (hb : ∀ i, HeightLE pt(B i) 0)
    (sep : ∀ i, ⟪pt(A i),pt(B i)⟫ = 0)
    (d : ℕ → ℕ) (pos : ∀ k, 0 < d k) :
    Tendsto (fun k => ∑ i, 2 * ((X.pairing (d k)).pair (indicator (A i k)) (indicator (B i k)) /
      (H(k) + Real.log (d k)))) U (𝓝 0) := by
  conv_rhs => rw [← show (∑ _i : ι, (0:ℝ)) = 0 by simp]
  apply tendsto_finsetSum
  intro i _
  have lim := (zero_contact_limit (X := X) (A := A i) (B := B i) (ha i) (hb i) (sep i) d pos).const_mul 2
  rw [mul_zero] at lim
  exact lim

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

theorem product_lower
    (ha : ∀ i, HeightLE pt(A i) 0) (hb : ∀ i, HeightLE pt(B i) 0)
    (sep : ∀ i, ⟪pt(A i),pt(B i)⟫ = 0)
    {r : ι → ℝ}
    (rate : ∀ i, Tendsto (fun k => Real.log (m i k) / S(k)) U (𝓝 (r i))) :
    ∑ i, r i * cost(i) ≤ (1-L) * R := by
  have pos := product_positive hm
  obtain ⟨_,big,_,total⟩ := share_limit D pos
  have whole := moving_limit X D (fun k => S(k))
    (represents_indicators (fun k => univ.sup (fun i => Y i k)))
    (represents_indicators (fun k => univ.sup (fun i => Z i k))) total
  have parts := tendsto_finsetSum univ fun i _ =>
    moving_limit X (m i) (fun k => S(k)) (represents_indicators (Y i)) (represents_indicators (Z i)) (rate i)
  have err := support_error_limit (A := A) (B := B) ha hb sep D pos
  have rhs := whole.add err
  rw [add_zero] at rhs
  refine le_of_tendsto_of_tendsto parts rhs ?_
  filter_upwards [big.eventually (eventually_ge_atTop 0)] with k hk
  have dv (i : ι) : m i k ∣ D k :=
    dvd_prod_of_mem (fun j => m j k) (mem_univ i)
  have le := divisor_many_lower (X := X.toAdelicModel) (A := fun i => A i k) (B := fun i => B i k)
    (Y := fun i => Y i k) (Z := fun i => Z i k) (m := fun i => m i k)  (fun i => hy i k) (fun i => hz i k)
    (fun i j ne => rest i j ne k) univ (pos k) dv
  simp only [inner_indicator_indicator,← mul_div_assoc,← sum_div,← add_div]
  exact div_le_div_of_nonneg_right le hk

end JetGeometry
