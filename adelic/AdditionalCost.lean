import SupportedContact

/-!
# The cost of a component on the second support

A single ideal pays for the entire extra component. A measurement
against the larger reference then certifies a lower bound on the sum.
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
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "ref(" B ")" => (ofConst U (indicator B) : X)
open scoped fwdDiff

theorem additional_cost (v : V) {A C D E : X.M.Sub Unit} (ha : IsDefinableFrom X.steps A)
    (hc : IsDefinableFrom X.steps C) (hd : IsDefinableFrom X.steps D)
    (h : IsCompl A D) (g : IsCompl A C) (sub : C ⊔ D ≤ E)
    (width : 0 < dim C - dim (C ⊓ D)) {δ : ℝ} (pos : 0 ≤ δ) :
    ∃ S : ℕ → X.M.Sub Unit, (∀ k, S k ≤ E) ∧ HeightLE pt(S) δ ∧
      ∃ n : ℕ, contact v pt(S) ref(D) n = δ := by
  have den := mul_pos v.normalizedLogNorm_pos width
  let a : ℝ≥0 := ⟨δ / (v.normalizedLogNorm * (dim C - dim (C ⊓ D))), div_nonneg pos den.le⟩
  obtain ⟨Y,le,cost,meas,_⟩ := place_cell (X := X) v ha hc hd h g a
  have eq : (a:ℝ) * v.normalizedLogNorm * (dim C - dim (C ⊓ D)) = δ := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ den.ne'
  obtain ⟨n,large⟩ := exists_nat_ge a
  rw [eq] at cost
  refine ⟨Y,fun k => (le k).trans sub,cost,n,?_⟩
  rw [meas,min_eq_right large,eq]

theorem table_lower {f : V → ℕ → ℝ} (zero : ∀ v, f v 0 = 0) (mono : ∀ v, Monotone (f v))
    {u : ℝ} (least : ∀ b : ℝ, (∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, f v n ≤ b) → u ≤ b)
    {z e : X} {δ : ℝ}
    (base : ∀ v (n : ℕ), f v n ≤ contact v z e n)
    (v₀ : V) (m : ℕ) (extra : ∀ n : ℕ, m ≤ n → f v₀ n + δ ≤ contact v₀ z e n)
    {c : ℝ} (bound : ∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, contact v z e n ≤ c) :
    u + δ ≤ c := by
  classical
  refine le_sub_iff_add_le.mp (least (c - δ) ?_)
  intro s n
  let k := max m n
  let q := insert v₀ s
  let a := fun v => contact v z e (k:ℝ≥0)
  have cap : ∑ v ∈ q, a v ≤ c := bound q k
  have inc (v : V) : f v n ≤ f v k := mono v (le_max_right m n)
  have ge : δ ≤ a v₀ - f v₀ n := by
    have h : f v₀ k + δ ≤ a v₀ := extra k (le_max_left m n)
    linarith [inc v₀]
  have bound : δ ≤ ∑ v ∈ q, (a v - f v n) :=
    ge.trans (single_le_sum (f := fun v => a v - f v n)
      (fun v _ => sub_nonneg.mpr ((inc v).trans (base v k))) (mem_insert_self v₀ s))
  rw [sum_sub_distrib] at bound
  have sub : ∑ v ∈ s, f v n ≤ ∑ v ∈ q, f v n :=
    sum_le_sum_of_subset_of_nonneg (subset_insert v₀ s)
      (fun v _ _ => (zero v).symm.trans_le (mono v (Nat.zero_le _)))
  linarith

end JetGeometry
