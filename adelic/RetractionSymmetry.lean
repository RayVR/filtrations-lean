import RetractionDistance
import DigitEnvelope

/-!
# Which variable determines a retained summand?

The maps at each place commute with local permutations.
Thus every variable that determines the point also
determines all its images. For a full digit window this
recovers the information point of the low residue.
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
local notation "K₀" => (Set.ofPred (fun z : X => HeightLE z 0))
local notation "R₀" v:max t:max y:max =>
  gradientOn K₀ (fun z => BusemannPairing.pair (HeightOneSpectrum.pairing v) z (t • y) / ((t : ℝ≥0) : ℝ))
local notation "P₀" y:max => gradientOn K₀ (fun z => ⟪y,z⟫)

theorem height_zero_perm (g : LocalPerm) {y : X} (hy : HeightLE y 0) : HeightLE (g • y) 0 :=
  fun Λ => (lipschitzHeight_localPerm_smul_le (T := 0) (fun _ => rfl)).trans (hy Λ)

theorem local_zero_perm (v : V) (t : ℝ≥0) (g : LocalPerm) (y : X) :
    R₀ v t (g • y) = g • (R₀ v t y) := by
  let r := R₀ v t y
  have gy := local_zero_gradient v t y
  have rule (z : X) :
      v.pairing.pair (g • z) (t • g • y) = v.pairing.pair z (t • y) := by
    rw [← smul_comm g,pairing_localPerm_smul]
  symm
  apply (local_zero_gradient v t (g • y)).unique
  refine ⟨height_zero_perm g gy.mem,?_,?_⟩
  · intro z hz
    have bound : v.pairing.pair (g⁻¹ • z) (t • y) / (t:ℝ) ≤ ⟪r,g⁻¹ • z⟫ :=
      gy.le_inner _ (height_zero_perm g⁻¹ hz)
    rw [← rule,← CatZeroCone.inner_group_smul g r (g⁻¹ • z),smul_inv_smul] at bound
    exact bound
  change ‖g • r‖ ^ 2 ≤ v.pairing.pair (g • r) (t • g • y) / (t:ℝ)
  rw [rule,CatZeroCone.norm_def,← group_smul_zero g,dist_smul,← CatZeroCone.norm_def]
  exact gy.norm_sq_le

theorem period_measurable (v : V) {t : ℝ≥0} (ht : 0 < t) {x y : X} (hx : HeightLE x 0)
    (same : v.pairing.SamePairing (t • y) (t • x))
    {α : Type} {G : SampleSpace → α} (hy : DependsOnVar y G) : DependsOnVar x G := by
  rw [← local_zero_period v ht hx same]
  intro g hg
  rw [← local_zero_perm,hy g hg]

theorem recover_summand_iff {α : Type} {G : SampleSpace → α} {x y : X}
    (hy : DependsOnVar y G) (acute : 0 ≤ ⟪y,x⟫) :
    condProj G (y ∔ x) = y ↔ condProj G x = 0 := by
  rw [coneAdd_comm]
  refine ⟨projection_vanishes,fun hidden => ?_⟩
  rw [hy.condProj_coneAdd (by rw [hidden,CatZeroCone.inner_zero_right]; exact acute),
    hidden,zero_coneAdd]

theorem conditional_removal {α : Type} {G : SampleSpace → α} {x y : X}
    (hy : DependsOnVar y G) (acute : 0 ≤ ⟪y,x⟫) (hidden : condProj G x = 0)
    (Λ : ℝ≥0) {T : X → ℝ} [IsLocalSum Λ T]
    (inv : ∀ g : LocalPerm, g • G = G → ∀ z, T (g • z) = T z) :
    lipschitzHeight Λ y T ≤ lipschitzHeight Λ (y ∔ x) T := by
  have h := lipschitzHeight_condProj_le (Λ := Λ) (y ∔ x) inv
  rwa [(recover_summand_iff hy acute).mpr hidden] at h

theorem period_nearest (v : V) {t : ℝ≥0} (ht : 0 < t) {x y : X} (hx : HeightLE x 0)
    (same : v.pairing.SamePairing (t • y) (t • x)) (total : HeightLE (y ∔ x) 0)
    (norm : ‖y‖ = ‖x‖) : P₀ y = (1/2 : ℝ≥0) • (y ∔ x) := by
  have g : IsGradientOn K₀ (fun z => ⟪y,z⟫) ((1/2 : ℝ≥0) • (y ∔ x)) := by
    refine ⟨show HeightLE _ 0 by simpa using total.smul (1/2),?_,?_⟩
    · intro z hz
      have le := sub_nonpos.mp (nonpos_of_mul_nonpos_right (period_separation v hx same hz)
        (mul_pos v.normalizedLogNorm_pos (NNReal.coe_pos.mpr ht)))
      rw [CatZeroCone.inner_smul_left,CatZeroCone.inner_comm (y ∔ x),CatZeroCone.inner_comm y]
      norm_num
      linarith only [le,inner_add_inner_le z y x]
    rw [CatZeroCone.norm_smul,mul_pow,norm_coneAdd_sq,CatZeroCone.inner_smul_right,
      inner_self_coneAdd,norm]
    norm_num
    linarith
  exact g.gradientOn_eq

end JetGeometry
