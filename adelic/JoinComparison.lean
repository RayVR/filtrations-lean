import JoinIncrement

/-!
# Comparison with one arbitrary support function

A list contributes an unrestricted real multiple of its
support. Divide by that coefficient to reduce the test
to a comparison of two ordinary finite joins.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology

namespace HeightGeometry.Joins
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L] {u : E → L} {p : E →ₗ[ℝ] ℝ}

variable {T : Type} [TopologicalSpace T] {q : E →ₗ[ℝ] C(T,ℝ)}

namespace Increment

variable (h : ConvexJoins u p) (det : Detects q u) (A : I → E)
  {f g : C(T,ℝ)} {c d : ℝ} (hf : Increment q u f c) (hg : Increment q u g d)
include h det hf hg

theorem compare_pos {a : ℝ} (ha : 0 < a) (le : f ≤ a • roof q A+g) :
    c ≤ a*val (supAll (u ∘ A))+d := by
  let Z : Unit → E := fun _ => 0
  have rz : roof q Z = 0 := by simp [roof,Z,Function.comp_def,supAll_const]
  have vz : val (supAll (u ∘ Z)) = 0 := by simp [Z,Function.comp_def,supAll_const,h.1]
  have le' : roof q Z+a⁻¹ • f ≤ roof q A+a⁻¹ • g := by
    have k := smul_le_smul_of_nonneg_left le (inv_nonneg.mpr ha.le)
    rw [smul_add,inv_smul_smul₀ ha.ne'] at k
    rwa [rz,zero_add]
  have b := mul_le_mul_of_nonneg_left
    (compare det Z A hf hg (inv_nonneg.mpr ha.le) le') ha.le
  rwa [vz,zero_add,mul_inv_cancel_left₀ ha.ne',mul_add,mul_inv_cancel_left₀ ha.ne'] at b

theorem compare_signed (a : ℝ) (le : f ≤ a • roof q A+g) :
    c ≤ a*val (supAll (u ∘ A))+d := by
  rcases lt_trichotomy a 0 with lt|rfl|gt
  · let Z : Unit → E := fun _ => 0
    have rz : roof q Z = 0 := by simp [roof,Z,Function.comp_def,supAll_const]
    have vz : val (supAll (u ∘ Z)) = 0 := by simp [Z,Function.comp_def,supAll_const,h.1]
    have pos := neg_pos.mpr lt
    have le' : (-a) • roof q A+f ≤ g := by
      rw [neg_smul,neg_add_eq_sub,sub_le_iff_le_add,add_comm g]
      exact le
    have k := smul_le_smul_of_nonneg_left le' (inv_nonneg.mpr pos.le)
    rw [smul_add,inv_smul_smul₀ pos.ne'] at k
    have t := mul_le_mul_of_nonneg_left (compare det A Z hf hg (inv_nonneg.mpr pos.le)
      (by rwa [rz,zero_add])) pos.le
    rw [vz,zero_add,mul_add,mul_inv_cancel_left₀ pos.ne',mul_inv_cancel_left₀ pos.ne'] at t
    linarith only [t]
  · rw [zero_smul,zero_add] at le
    have t := compare det A A hf hg one_pos.le
      (by simpa only [one_smul] using (add_le_add_right le (roof q A)))
    linarith only [t]
  exact compare_pos h det A hf hg gt le

end Increment
end HeightGeometry.Joins
