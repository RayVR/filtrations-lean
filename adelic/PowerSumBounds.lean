import DominantWeights

/-!
# A fixed power sum detects the largest complex modulus

The eventual bounds use the reverse triangle inequality
for the selected term. The constants may depend on the
tuple but have no dependence on the exponent.
-/

noncomputable section
open Filter Topology Function Real

namespace HeightGeometry.Powers
variable {ι : Type} [Fintype ι]

def probe {R : Type*} [CommRing R] (x : ι → R) (n : ℕ) : R :=
  ∑ i, (weight i : R) * x i ^ n

variable [Nonempty ι]

theorem remainder [DecidableEq ι] (f : ι → ℂ) (i : ι)
    (h : ∀ j, j ≠ i → 2 * (Fintype.card ι : ℝ) * ‖f j‖ ≤ ‖f i‖) :
    2 * ‖∑ j ∈ Finset.univ.erase i, f j‖ ≤ ‖f i‖ := by
  let s := Finset.univ.erase i
  have n : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ n
  calc
    _ ≤ (Fintype.card ι : ℝ) * (2 * ∑ j ∈ s, ‖f j‖) := by
      gcongr
      exact norm_sum_le _ _
    _ = ∑ j ∈ s, 2 * (Fintype.card ι : ℝ) * ‖f j‖ := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ ∑ _j ∈ s, ‖f i‖ :=
      Finset.sum_le_sum fun j hj => h j (Finset.mem_erase.mp hj).1
    _ = (s.card : ℝ) * ‖f i‖ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.card_le_univ) (norm_nonneg _)

theorem norm_bounds (x : ι → ℂ) (pos : 0 < ⨆ i, ‖x i‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (⨆ i, ‖x i‖)^n ≤ ‖probe x n‖ ∧
        ‖probe x n‖ ≤ (3*c) * (⨆ i, ‖x i‖)^n := by
  classical
  obtain ⟨i,eq,last⟩ := last_largest (fun j => ‖x j‖)
  have ok := dominates (fun j => ‖x j‖) (fun _ => norm_nonneg _) i
    (pos.trans_eq eq.symm) (fun j => (Finite.le_ciSup _ j).trans_eq eq.symm) last
  have p : 0 < (weight i : ℝ) := Nat.cast_pos.mpr (weight_pos i)
  refine ⟨weight i / 2,by positivity,?_⟩
  filter_upwards [ok] with n hn
  let f : ι → ℂ := fun j => (weight j : ℂ) * x j ^ n
  have nf (j : ι) : ‖f j‖ = weight j * ‖x j‖ ^ n := by
    unfold f
    rw [norm_mul,Complex.norm_natCast,norm_pow]
  have r := remainder f i (by simp only [nf]; exact hn)
  have top : ‖f i‖ = weight i * (⨆ j, ‖x j‖) ^ n := by rw [nf,eq]
  let v := ∑ j ∈ Finset.univ.erase i, f j
  have e : probe x n = f i + v := (Finset.add_sum_erase _ f (Finset.mem_univ i)).symm
  have low := norm_sub_norm_le (f i) (-v)
  rw [norm_neg,sub_neg_eq_add] at low
  have hi := norm_add_le (f i) v
  rw [e]
  change 2 * ‖v‖ ≤ _ at r
  constructor <;> linarith only [low,hi,r,top]

end HeightGeometry.Powers
