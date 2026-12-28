import DivisorMany
import FreeReference

/-!
# Heights of finite joins of indicators

Subadditivity gives an upper bound for the height of a join.
The estimate from local contact supplies the reverse bound
when each factor admits an exact test.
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

theorem indicator_sum_height {ι : Type} {Y : ι → ℕ → X.M.Sub Unit}
    {a : ι → ℝ} (hy : ∀ i, HeightLE pt(Y i) (a i)) (s : Finset ι) :
    HeightLE join(Y,s) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have zero : join(Y,∅) = 0 := by
      refine (represents_indicators _).unique Represents.zero fun k => ?_
      ext c
      rw [Finset.sup_empty,step_zero,step_indicator]
      split_ifs <;> rfl
    rw [zero,sum_empty]
    exact heightLE_zero
  | @insert i s hi ih =>
    have eq : join(Y,insert i s) = pt(Y i) ⊔ join(Y,s) := by
      refine (represents_indicators _).unique
        ((represents_indicators (Y i)).sup (represents_indicators _)) fun k => ?_
      apply RealFiltration.ext
      intro c
      simp only [Finset.sup_insert,step_sup,step_indicator]
      split_ifs <;> simp
    rw [eq,sum_insert hi]
    intro Λ
    simpa using lipschitzHeight_sup_le.trans (add_le_add (hy i Λ) (ih Λ))

theorem indicator_sum_free {ι : Type} {Z : ι → ℕ → X.M.Sub Unit}
    (hz : ∀ i, HeightLE pt(Z i) 0) (s : Finset ι) :
    HeightLE join(Z,s) 0 := by
  simpa using indicator_sum_height (a := fun _ => 0) hz s

theorem zero_contact_limit {A B : ℕ → X.M.Sub Unit}
    (ha : HeightLE pt(A) 0) (hb : HeightLE pt(B) 0) (orth : ⟪pt(A),pt(B)⟫ = 0)
    (d : ℕ → ℕ) (pos : ∀ k, 0 < d k) :
    Tendsto (fun k => (X.pairing (d k)).pair (indicator (A k)) (indicator (B k)) /
      (H(k) + Real.log (d k))) U (𝓝 0) := by
  obtain ⟨mem,_,_,rate⟩ := share_limit d pos
  have floor : 0 ≤ (movingDivisor X d).excess pt(A) pt(B) :=
    sub_nonneg.mpr ((movingDivisor X d).inner_le _ _)
  have val := le_antisymm (zero_reference d pos ha hb) (by
    rw [mul_zero]
    exact mul_nonneg (sub_nonneg.mpr mem.2) floor)
  rw [mul_zero] at val
  have left := moving_limit X d _ (represents_indicators A) (represents_indicators B) rate
  have right := rate.mul ((represents_indicators A).tendsto_inner (represents_indicators B))
  rw [val] at left
  rw [orth,mul_zero] at right
  have sum := left.add right
  rw [zero_add] at sum
  exact sum.congr fun k => by ring

end JetGeometry
