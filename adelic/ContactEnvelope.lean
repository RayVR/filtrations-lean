import CenteredGrowth

/-!
# Bounds at a specified height slope

A test by a weight of height zero gives a lower bound
on a single Lipschitz envelope. The same statement holds
for a finite sum over places. The sum of the local
Lipschitz constants determines the slope.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)

theorem contact_variation (v : V) (z y d : X) (t : ℝ≥0) :
    contact v z d t - contact v y d t ≤
      2 * v.normalizedLogNorm * ‖t • d‖ * dist y z := by
  have h := v.pairing.pair_sub_pair_le_mul_dist_left z y (t • d)
  rw [one_mul,dist_comm z y] at h
  have k := CatZeroCone.inner_sub_inner_le (t • d) y z
  rw [CatZeroCone.inner_comm _ y,CatZeroCone.inner_comm _ z] at k
  unfold contact
  linarith only [mul_le_mul_of_nonneg_left h v.normalizedLogNorm_pos.le,
    mul_le_mul_of_nonneg_left k v.normalizedLogNorm_pos.le]

theorem sum_contact_le_envelope (z : X) {d : X} (hd : HeightLE d 0) (s : Finset V)
    (t : V → ℝ≥0) {Λ : ℝ≥0}
    (cost : (∑ v ∈ s, 2 * v.normalizedLogNorm * ‖t v • d‖) ≤ (Λ:ℝ)) :
    (∑ v ∈ s, contact v z d (t v)) ≤ lipschitzHeight Λ z := by
  refine le_ciInf fun q => ?_
  obtain ⟨⟨y,c⟩,mem⟩ := q
  change _ ≤ c - (0 : X → ℝ) y + Λ * dist y z
  rw [Pi.zero_apply,sub_zero]
  have hy : HeightLE y c := height_iff_closure.mpr (subset_closure mem)
  have base : (∑ v ∈ s, contact v y d (t v)) ≤ c := by
    simpa using contact_budget s t hy hd
  have move := Finset.sum_le_sum (s := s) (fun v _ => contact_variation v z y d (t v))
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at move
  exact (sub_le_iff_le_add'.mp (move.trans
    (mul_le_mul_of_nonneg_right cost dist_nonneg))).trans (add_le_add_left base _)

theorem contact_le_envelope (v : V) (z : X) {d : X} (hd : HeightLE d 0) (t : ℝ≥0)
    {Λ : ℝ≥0} (cost : 2 * v.normalizedLogNorm * ‖t • d‖ ≤ (Λ:ℝ)) :
    contact v z d t ≤ lipschitzHeight Λ z := by
  simpa using sum_contact_le_envelope z hd {v} (fun _ => t) (Λ := Λ) (by simpa)

end JetGeometry
