import ResidueCriterion
import PlaceSamples

/-!
# Equal initial segments with endpoints of different heights

For the segment from x to y, the point at fraction t is
(1-t) • x ∔ t • y. Specify a fraction strictly below one.
One segment of height zero has other continuations of the
same length. Their endpoints can have infinite height and
can exceed any specified sublinear threshold.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry EntropyCone Function LatticeBox DigitProfile
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)

theorem initial_agreement {x w u : X} (same : w ∔ x = u ∔ x)
    {r s : ℝ≥0} (le : r ≤ s) :
    s • x ∔ r • w = s • x ∔ r • u := by
  obtain ⟨a,rfl⟩ := exists_add_of_le le
  have eq := congrArg (fun y : X => r • y ∔ a • x) same
  simp only [smul_coneAdd,coneAdd_smul_coneAdd_smul] at eq
  rw [coneAdd_comm,eq,coneAdd_comm]

variable (X) in
theorem common_initial_segment (v : V)
    {R : (SampleSpace → Unit → ZMod (v.p ^ 1))} (hr : Uniform R) {ρ : ℝ≥0} (short : ρ < 1) :
    let x := info X R
    ∃ u : X, IsCentered u ∧ HeightLE u 0 ∧
      (∀ t : ℝ≥0, t ≤ 1 → HeightLE ((1-t) • x ∔ t • u) 0) ∧
      ∀ b : ℝ≥0 → ℝ, (∀ t, 0 ≤ b t) →
        Tendsto (fun t : ℝ≥0 => b t / (t:ℝ)) atTop (𝓝 0) →
        ∃ w : X, IsCentered w ∧ ‖w‖ = ‖u‖ ∧ dist x w = dist x u ∧
          (∀ t : ℝ≥0, t ≤ ρ → (1-t) • x ∔ t • w = (1-t) • x ∔ t • u) ∧
          (∀ᶠ t : ℝ≥0 in atTop, b t < contact v w x t) ∧
          ∀ c, ¬ HeightLE w c := by
  intro x
  obtain ⟨y,cy,hy,_,orth,_,_,many⟩ := residue_criterion X v hr zero_lt_one
  let δ : ℝ≥0 := 1 - ρ
  have pos : 0 < δ := tsub_pos_of_lt short
  have hp : 0 < (δ:ℝ) := NNReal.coe_pos.mpr pos
  have cheap : HeightLE (δ • y) 0 := by simpa using hy.smul δ
  refine ⟨δ • y,inferInstance,cheap,?_,?_⟩
  · intro t _
    simpa using ((heightLE_info_zero (X := X) R).smul (1-t)).coneAdd (cheap.smul t)
  intro b nonneg slow
  have scaled : Tendsto (fun t : ℝ≥0 => b t / (δ:ℝ) / (t:ℝ)) atTop (𝓝 0) := by
    simpa only [div_right_comm (b _) _ (δ:ℝ),zero_div] using slow.div_const (δ:ℝ)
  obtain ⟨z,cz,norm,zero,agree,high,_,_,inf⟩ :=
    (many (fun t => b t / (δ:ℝ)) (fun t => div_nonneg (nonneg t) hp.le)).mp scaled
  have same : z ∔ x = y ∔ x := by simpa using agree 1 le_rfl
  have equal : ‖δ • z‖ = ‖δ • y‖ := by rw [CatZeroCone.norm_smul,CatZeroCone.norm_smul,norm]
  refine ⟨δ • z,inferInstance,equal,?_,?_,?_,?_⟩
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_eq,dist_sq_eq,equal,CatZeroCone.inner_smul_right,CatZeroCone.inner_smul_right,
      show ⟪x,z⟫ = 0 from zero,show ⟪x,y⟫ = 0 from orth]
  · intro t le
    have small : t * δ ≤ 1-t :=
      (mul_le_of_le_one_left (show 0 ≤ δ from bot_le) (le.trans short.le)).trans (tsub_le_tsub_left le 1)
    rw [smul_smul,smul_smul]
    exact initial_agreement same small
  · filter_upwards [high] with t gt
    rw [contact_scale,mul_comm]
    exact (div_lt_iff₀ hp).mp gt
  intro c h
  obtain ⟨d,hd⟩ := height_smul_finite ⟨c,h⟩ δ⁻¹
  rw [inv_smul_smul₀ pos.ne'] at hd
  exact inf d hd

end JetGeometry
