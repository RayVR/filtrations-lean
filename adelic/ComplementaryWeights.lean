import Mathlib

/-!
# Complementary weights for a nonnegative symmetric matrix

Maximize the quadratic objective on the box with upper endpoints
max(0, bᵢ / Gᵢᵢ). A change in one coordinate gives the complementarity
conditions. Nonnegativity of the entries makes the box large enough.
A zero diagonal entry is allowed if the corresponding demand is nonpositive.
Positive semidefiniteness is unnecessary for this step.
-/

noncomputable section
open scoped NNReal

namespace JetGeometry

private theorem one_coordinate {g h b w : ℝ}
    (nonneg : 0 ≤ g) (zero : g = 0 → b ≤ 0) (lower : 0 ≤ w)
    (upper : w ≤ max (b/g) 0) (cross : w*g ≤ h)
    (best : ∀ y : ℝ, 0 ≤ y → y ≤ max (b/g) 0 →
      (y-w)*(2*(b-h)-(y-w)*g) ≤ 0) :
    b ≤ h ∧ w*(h-b) = 0 := by
  rcases nonneg.eq_or_lt with off|pos
  · have no := zero off.symm
    rw [← off,div_zero,max_self] at upper
    rw [← off,mul_zero] at cross
    exact ⟨no.trans cross,by rw [le_antisymm upper lower,zero_mul]⟩
  let y := w+(b-h)/g
  have change : (y-w)*g = b-h := by
    dsimp [y]
    rw [add_sub_cancel_left,div_mul_cancel₀ _ pos.ne']
  have cap : y ≤ b/g := (le_div_iff₀ pos).mpr (by linarith)
  rcases le_total 0 y with yes|no
  · have maxAt := best y yes (cap.trans (le_max_left _ _))
    rw [← change] at maxAt
    have le : (y-w)^2*g ≤ 0 := by linarith only [maxAt]
    have eq := sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_left le pos) (sq_nonneg _))
    rw [eq,zero_mul] at change
    exact ⟨by linarith,by rw [show h-b = 0 by linarith,mul_zero]⟩
  have slope : b-h ≤ -(w*g) := by linarith [mul_nonpos_of_nonpos_of_nonneg no pos.le]
  have maxAt := best 0 le_rfl (le_max_right _ _)
  have le : w^2*g ≤ 0 := by
    linarith only [maxAt,mul_le_mul_of_nonneg_left slope lower]
  have eq := sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_left le pos) (sq_nonneg _))
  exact ⟨by rw [eq,zero_mul] at slope; linarith,by rw [eq,zero_mul]⟩

variable {I : Type} [Fintype I] {G : I → I → ℝ} {b : I → ℝ}

local notation "K[" w ", " i "]" => (∑ j, (w j : ℝ) * G j i)
local notation "D[" w "]" => (∑ i, (w i : ℝ) * (2*b i - K[w,i]))

private theorem symmetric_sum (symm : ∀ i j, G i j = G j i) (x y : I → ℝ≥0) :
    ∑ i, (x i : ℝ)*K[y,i] = ∑ i, (y i : ℝ)*K[x,i] := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symm i j]
  ring

/-- The exact change in the objective when one coordinate changes. -/
private theorem coordinate_change (symm : ∀ i j, G i j = G j i)
    (x y : I → ℝ≥0) (i : I) (same : ∀ j, j ≠ i → y j = x j) :
    D[y] - D[x] = ((y i : ℝ)-x i)*(2*(b i - K[x,i])-((y i : ℝ)-x i)*G i i) := by
  have row : K[y,i] - K[x,i] = ((y i : ℝ)-x i)*G i i := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · ring
    · intro j _ ne
      rw [same j ne,sub_self]
    simp
  calc
    _ = (D[y] + ∑ j, (x j : ℝ)*K[y,j]) - (D[x] + ∑ j, (y j : ℝ)*K[x,j]) := by
      rw [symmetric_sum symm x y]
      ring
    _ = ∑ j, ((y j : ℝ)-x j)*(2*b j-K[y,j]-K[x,j]) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · rw [← row]
        ring
      · intro j _ ne
        rw [same j ne,sub_self,zero_mul]
      simp

/-- The weighted sums dominate every demand. Only tight rows can
have positive weight. -/
theorem complementary_weights (symm : ∀ i j, G i j = G j i)
    (nonneg : ∀ i j, 0 ≤ G i j) (zero : ∀ i, G i i = 0 → b i ≤ 0) :
    ∃ w : I → ℝ≥0, ∀ i, b i ≤ K[w,i] ∧ (w i : ℝ)*(K[w,i]-b i) = 0 := by
  classical
  let cap (i : I) := (b i/G i i).toNNReal
  have cont : Continuous (fun x : I → ℝ≥0 => D[x]) := by fun_prop
  obtain ⟨x,hx,opt⟩ := (isCompact_Icc (a := (0 : I → ℝ≥0)) (b := cap)).exists_isMaxOn
    ⟨0,le_rfl,zero_le⟩ cont.continuousOn
  refine ⟨x,fun i => one_coordinate (nonneg i i) (zero i) (x i).coe_nonneg ?_ ?_ ?_⟩
  · simpa only [cap,Real.coe_toNNReal'] using
      (NNReal.coe_le_coe.mpr (hx.2 i) : (x i : ℝ) ≤ cap i)
  · exact Finset.single_le_sum (f := fun j => (x j : ℝ)*G j i)
      (fun j _ => mul_nonneg (x j).coe_nonneg (nonneg j i)) (Finset.mem_univ i)
  intro v nv small
  let y := Function.update x i v.toNNReal
  have same (j : I) (ne : j ≠ i) : y j = x j := Function.update_of_ne ne ..
  have value : (y i : ℝ) = v := by simp [y,Real.toNNReal_of_nonneg nv]
  have inside : y ∈ Set.Icc (0 : I → ℝ≥0) cap := by
    refine ⟨zero_le, fun j => ?_⟩
    by_cases eq : j = i
    · subst j
      rw [← NNReal.coe_le_coe,value,show (cap i : ℝ) = _ from Real.coe_toNNReal' _]
      exact small
    rw [same j eq]
    exact hx.2 j
  have le : D[y] - D[x] ≤ 0 := sub_nonpos.mpr (opt inside)
  rw [coordinate_change symm x y i same,value] at le
  exact le

end JetGeometry
