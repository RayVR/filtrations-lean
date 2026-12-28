import ContactEnvelope

/-!
# Uniform sublinear growth for each centered point

Fix the point first. The threshold depth works for all
tests of height zero within a given bound on the sum of
their local Lipschitz constants. In particular it works
for all uniform residues at a fixed finite place.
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

theorem centered_envelope_lt (z : X) [IsCentered z] {K ε : ℝ}
    (hk : 0 < K) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, lipschitzHeight (⟨K * (n:ℝ),mul_nonneg hk.le (Nat.cast_nonneg n)⟩) z < ε * n := by
  let L : ℕ → ℝ≥0 := fun n => ⟨K * (n:ℝ),mul_nonneg hk.le (Nat.cast_nonneg n)⟩
  have high : Tendsto L atTop atTop :=
    NNReal.tendsto_coe_atTop.mp (by
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop hk : Tendsto (fun n : ℕ => K * n) atTop atTop))
  obtain ⟨a,pa,small⟩ := exists_pos_mul_lt pos K
  filter_upwards [((centered_sublinear z).comp high).eventually_lt_const pa,
    eventually_gt_atTop 0] with n upper pn
  change lipschitzHeight (L n) z / (L n : ℝ) < a at upper
  have val : (L n : ℝ) = K * n := rfl
  rw [val] at upper
  have pn' : (0 : ℝ) < n := by exact_mod_cast pn
  apply ((div_lt_iff₀ (mul_pos hk pn')).mp upper).trans
  rw [← mul_assoc,mul_comm a]
  exact mul_lt_mul_of_pos_right small pn'

theorem uniform_contact_lt (z : X) [IsCentered z] {K ε : ℝ}
    (hk : 0 < K) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : X), HeightLE d 0 → ∀ (s : Finset V) (t : V → ℝ≥0),
      (∑ v ∈ s, 2 * v.normalizedLogNorm * ‖t v • d‖) ≤ K * n →
        (∑ v ∈ s, contact v z d (t v)) < ε * n := by
  filter_upwards [centered_envelope_lt z hk pos] with n high d hd s t cost
  exact lt_of_le_of_lt (sum_contact_le_envelope z hd s t (by exact cost)) high

theorem uniform_residue_lt (v : V) (z : X) [IsCentered z] {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R : (SampleSpace → Unit → ZMod (v.p ^ 1)), Uniform R →
      contact v z (info X R) n < ε * n := by
  have log : 0 < Real.log v.p := Real.log_pos (by exact_mod_cast v.prime_p.one_lt)
  have hk := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) v.normalizedLogNorm_pos)
    (Real.sqrt_pos.mpr log)
  filter_upwards [centered_envelope_lt z hk pos] with n high R hr
  have sq : ‖info X R‖ ^ 2 = Real.log v.p := by
    simpa [Nat.card_fun] using (hr.norm_info_sq (X := X))
  refine lt_of_le_of_lt (contact_le_envelope v z (heightLE_info_zero R) n ?_) high
  change _ ≤ 2 * v.normalizedLogNorm * Real.sqrt (Real.log v.p) * (n:ℝ)
  rw [CatZeroCone.norm_smul,NNReal.coe_natCast,← sq,
    Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
  exact le_of_eq (by ring)

end JetGeometry
