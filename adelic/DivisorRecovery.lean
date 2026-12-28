import HeightShare
import SymmetryCriterion

/-!
# A complete family of height tests on the orbit

Each inequality holds on the entire closed set of height
bounds. On a changed complement the test at its own divisor
is sharp. A zero height share separates the weight from
the closure of all weights of finite height.
-/

noncomputable section
open Discrete Discrete.PartitionProfile NumberField IsDedekindDomain ValuedModule RankModule MetricLattice RealFiltration
  CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
variable {A C D : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)
  (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
  (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
  (large : Tendsto (fun k => Real.log (m k)) (hyperfilter ℕ) atTop)
local notation "t" => (fun k => (n k : F))
local notation "ht" => (fun k => (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn k)) : (n k : F) ≠ 0))
local notation "f" => (splitEquiv h t ht)
local notation "Q" => (movingDivisor X m)
local notation "miss" => (Tendsto (fun k => Real.log (Nat.gcd (m k) (n k)) / Real.log (m k))
  (hyperfilter ℕ) (𝓝 0))
variable (σ : ℕ → LocalPerm)
local notation "ρ" => (relabelEquiv X σ)
local notation "T" => (Equiv.trans ρ (Equiv.trans f (Equiv.symm ρ)))
local notation "e" => (regularAction T (conjugate_regular X h σ t ht))
local notation "z₀" => (ofConst (hyperfilter ℕ) (indicator C) : X)
local notation "d₀" => (ofConst (hyperfilter ℕ) (indicator D) : X)
local notation "r" => (dim C - dim (C ⊓ D))
local notation "u" => (Equiv.symm ρ z₀)
local notation "w" => (Equiv.symm ρ d₀)
local notation "l" => (heightShare n)
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))

include hd hm in
theorem divisor_test {x : X} {b : ℝ} (cost : HeightLE x b) :
    (1 - heightShare m) * (Q).excess x w ≤ heightShare m * b := by
  obtain ⟨_,big,left,right⟩ := share_limit m hm
  exact moving_test hd m σ _ big left right cost

include ha hc hd h g in
theorem sharp_divisor :
    (1 - l) * (movingDivisor X n).excess (e u) w = (1 - l) * r := by
  obtain ⟨_,big,_,right⟩ := share_limit n hn
  rw [conjugate_indicator hc h n hn σ,← moving_excess_relabel n σ,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  refine tendsto_nhds_unique (divisor_profile ha hc hd h g n hn n hn _ big right)
    ((right.mul_const r).congr fun k => ?_)
  rw [Nat.gcd_self]

include ha hc hd h g in
theorem height_share_iff (diff : C ≠ D) (b : ℝ) :
    HeightLE (e u) b ↔ (1 - l) * r ≤ l * b := by
  constructor
  · intro hy
    rw [← sharp_divisor ha hc hd h g n hn σ]
    exact divisor_test hd n hn σ hy
  intro pay
  obtain ⟨mem,_,left,right⟩ := share_limit n hn
  have positive : 0 < l := by
    refine mem.1.lt_of_ne ?_
    intro zero
    rw [← zero,zero_mul,sub_zero,one_mul] at pay
    exact (interval_width h g diff).not_ge pay
  have rate : Tendsto (fun k => Real.log (n k) / H(k)) U (𝓝 ((1-l)/l)) := by
    refine (right.div left positive.ne').congr fun k => ?_
    have nonneg : 0 ≤ Real.log (n k) := Real.log_nonneg (by exact_mod_cast hn k)
    change Real.log (n k) / (H(k) + Real.log (n k)) / (H(k) / (H(k) + Real.log (n k))) = _
    field_simp
  rw [conjugate_indicator hc h n hn σ,relabel_inverse_height,profile_height ha hc hd h g n hn rate,
    div_mul_eq_mul_div,div_le_iff₀' positive]
  exact pay

include ha hc hd h g in
theorem divisor_recovery (diff : C ≠ D) (b : ℝ) :
    HeightLE (e u) b ↔ ∀ m : ℕ → ℕ, (∀ k, 0 < m k) →
      (1 - heightShare m) * (movingDivisor X m).excess (e u) w ≤ heightShare m * b := by
  refine ⟨fun pay m pos => divisor_test hd m pos σ pay,fun all => ?_⟩
  rw [height_share_iff ha hc hd h g n hn σ diff,← sharp_divisor ha hc hd h g n hn σ]
  exact all n hn

include ha hc hd h g in
theorem zero_share_outside (diff : C ≠ D) (zero : l = 0) :
    e u ∉ closure {y : X | ∃ b, HeightLE y b} := by
  let score := fun y => (movingDivisor X n).excess y w
  have bound : {y : X | ∃ b, HeightLE y b} ⊆ {y | score y ≤ 0} := by
    rintro y ⟨b,cost⟩
    change score y ≤ 0
    have test := divisor_test hd n hn σ cost
    simpa only [zero,sub_zero,one_mul,zero_mul] using test
  intro mem
  have le : score (e u) ≤ 0 :=
    closure_minimal bound (isClosed_le (by unfold score BusemannPairing.excess; fun_prop)
      continuous_const) mem
  have exact := sharp_divisor ha hc hd h g n hn σ
  rw [zero,sub_zero,one_mul,one_mul] at exact
  exact (interval_width h g diff).not_ge (exact.symm.trans_le le)

end JetGeometry
