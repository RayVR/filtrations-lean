import HeightShare

/-!
# Pass from separate height scales to one scale

The logarithmic mass of each factor has a limit as a
fraction of the common scale. The identity between the
two fractions also covers a zero height coefficient.
-/

noncomputable section
open Finset Filter Topology
namespace JetGeometry
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℕ → ℕ}
  (hm : ∀ i k, 0 < m i k)
local notation "D" => (fun k => ∏ i, m i k)
local notation "S(" k ")" => (H(k) + Real.log (D k))
local notation "L" => (heightShare D)
include hm

theorem product_positive (k : ℕ) : 0 < D k :=
  prod_pos fun i _ => hm i k

theorem product_shares :
    ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i, r i) = 1-L ∧
      (∀ i, Tendsto (fun k => Real.log (m i k) / S(k)) U (𝓝 (r i))) ∧
      ∀ i, r i * heightShare (m i) = L * (1-heightShare (m i)) := by
  obtain ⟨_,_,base,rate⟩ := share_limit D (product_positive hm)
  let f (i : ι) (k : ℕ) := Real.log (m i k) / S(k)
  have summass (k : ℕ) : ∑ i, f i k = Real.log (D k)/S(k) := by
    unfold f
    rw [← sum_div,Nat.cast_prod,Real.log_prod]
    exact fun i _ => Nat.cast_ne_zero.mpr (hm i k).ne'
  have pos (i : ι) (k : ℕ) : 0 ≤ f i k :=
    div_nonneg (Real.log_natCast_nonneg _) (add_nonneg (by positivity) (Real.log_natCast_nonneg _))
  have one (i : ι) : ∃ x ∈ Set.Icc (0:ℝ) 1, Tendsto (f i) U (𝓝 x) := by
    obtain ⟨x,mem,lim⟩ := isCompact_Icc.ultrafilter_le_nhds (s := Set.Icc (0:ℝ) 1)
      ((U).map (f i)) (by
        rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
        change ∀ᶠ k in U, f i k ∈ Set.Icc (0:ℝ) 1
        refine Eventually.of_forall fun k => ⟨pos i k,?_⟩
        apply le_trans (single_le_sum (f := fun j => f j k) (fun j _ => pos j k) (mem_univ i))
        rw [summass]
        have nz : 0 < S(k) := add_pos_of_pos_of_nonneg (by positivity) (Real.log_natCast_nonneg _)
        exact (div_le_one nz).mpr (le_add_of_nonneg_left (by positivity)))
    rw [Ultrafilter.coe_map] at lim
    exact ⟨x,mem,lim⟩
  choose r mem lim using one
  refine ⟨r,fun i => (mem i).1,?_,lim,?_⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum univ fun i _ => lim i)
      (rate.congr fun k => (summass k).symm)
  intro i
  obtain ⟨_,_,a,b⟩ := share_limit (m i) (hm i)
  refine tendsto_nhds_unique ((lim i).mul a) ((base.mul b).congr fun k => ?_)
  unfold f
  ring

end JetGeometry
