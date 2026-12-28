import ZeroRetraction

/-!
# The local defect and the change of depth

The retraction minimizes the local defect on points
of height zero. Its norm records the minimum. A change
of depth costs at most the decrease in squared norm.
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

theorem zero_projection_dist (y w : X) : dist (P₀ y) (P₀ w) ≤ dist y w := by
  apply (nearest_zero_gradient y).dist_le_of_lipschitz_sub (nearest_zero_gradient w)
    _ dist_nonneg
  linarith only [inner_sub_sub_add_le_dist_mul_dist y w (P₀ y) (P₀ w)]

theorem zero_pythagoras (y : X) {z : X} (hz : HeightLE z 0) :
    dist y (P₀ y) ^ 2 + dist (P₀ y) z ^ 2 ≤ dist y z ^ 2 := by
  simp only [dist_sq_eq]
  have g := nearest_zero_gradient y
  linarith only [g.apply_self_eq_norm_sq,g.le_inner z hz]

theorem local_minimum (v : V) {t : ℝ≥0} (ht : 0 < t) (y : X) {z : X} (hz : HeightLE z 0) :
    (t:ℝ) ^ 2 * (‖y‖ ^ 2 - ‖R₀ v t y‖ ^ 2 + dist (R₀ v t y) z ^ 2) ≤
      2 * v.pairing.defect (t • z) (t • y) := by
  have h := (local_zero_gradient v t y).le_inner z hz
  rw [div_le_iff₀ (NNReal.coe_pos.mpr ht)] at h
  rw [BusemannPairing.defect,BusemannPairing.smul_left,CatZeroCone.norm_smul,
    CatZeroCone.norm_smul,dist_sq_eq]
  linarith only [mul_le_mul_of_nonneg_left h t.coe_nonneg]

theorem local_defect (v : V) {t : ℝ≥0} (ht : 0 < t) (y : X) :
    2 * v.pairing.defect (t • R₀ v t y) (t • y) =
      (t:ℝ) ^ 2 * (‖y‖ ^ 2 - ‖R₀ v t y‖ ^ 2) := by
  have eq := (local_zero_gradient v t y).apply_self_eq_norm_sq
  rw [div_eq_iff (NNReal.coe_pos.mpr ht).ne'] at eq
  rw [BusemannPairing.defect,BusemannPairing.smul_left,eq,CatZeroCone.norm_smul,CatZeroCone.norm_smul]
  ring

theorem local_full_iff (v : V) {t : ℝ≥0} (ht : 0 < t) (y : X) :
    ‖R₀ v t y‖ = ‖y‖ ↔ ∃! z : X, HeightLE z 0 ∧ v.pairing.SamePairing (t • y) (t • z) := by
  constructor
  · intro full
    have zero := local_defect v ht y
    rw [full,sub_self,mul_zero] at zero
    refine ⟨R₀ v t y,⟨(local_zero_gradient v t y).mem,fun u =>
      (v.pairing.pair_eq_of_defect_nonpos u (by linarith only [zero] :
        v.pairing.defect (t • R₀ v t y) (t • y) ≤ 0)).symm⟩,?_⟩
    exact fun z hz => (local_zero_period v ht hz.1 hz.2).symm
  rintro ⟨z,⟨hz,same⟩,_⟩
  rw [local_zero_period v ht hz same]
  have eq := (sq_eq_sq₀ (CatZeroCone.norm_nonneg _) (CatZeroCone.norm_nonneg _)).mp
    (same_norm (v := v) same)
  rw [CatZeroCone.norm_smul,CatZeroCone.norm_smul] at eq
  exact (mul_left_cancel₀ (NNReal.coe_pos.mpr ht).ne' eq).symm

theorem local_depth_antitone (v : V) (y z : X) {s t : ℝ≥0} (hs : 0 < s) (le : s ≤ t) :
    v.pairing.pair z (t • y) / (t:ℝ) ≤ v.pairing.pair z (s • y) / (s:ℝ) := by
  have ht := hs.trans_le le
  have small : s / t ≤ 1 := (div_le_one ht).mpr le
  have law : ((s / t : ℝ≥0) : ℝ) * v.pairing.pair z (t • y) ≤
      v.pairing.pair z ((s / t * t) • y) := by
    have h := ray_concavity v z y NNReal.factorial_pos (add_tsub_cancel_of_le small) t 0
    simpa only [zero_smul,mul_zero,add_zero,BusemannPairing.zero_right] using! h
  rw [div_mul_cancel₀ _ ht.ne',NNReal.coe_div,div_mul_eq_mul_div] at law
  rw [le_div_iff₀ (NNReal.coe_pos.mpr hs),div_mul_eq_mul_div,mul_comm _ (s:ℝ)]
  exact law

theorem local_motion (v : V) (y : X) {s t : ℝ≥0} (hs : 0 < s) (le : s ≤ t) :
    dist (R₀ v s y) (R₀ v t y) ^ 2 ≤ ‖R₀ v s y‖ ^ 2 - ‖R₀ v t y‖ ^ 2 := by
  have g := local_zero_gradient v t y
  have bound := (local_depth_antitone v y (R₀ v t y) hs le).trans
    ((local_zero_gradient v s y).le_inner _ g.mem)
  rw [dist_sq_eq]
  linarith only [bound,g.apply_self_eq_norm_sq]

theorem local_motion_nearest (v : V) {t : ℝ≥0} (ht : 0 < t) (y : X) :
    dist (R₀ v t y) (P₀ y) ^ 2 ≤ ‖R₀ v t y‖ ^ 2 - ‖P₀ y‖ ^ 2 := by
  have g := nearest_zero_gradient y
  have h := (local_zero_gradient v t y).le_inner (P₀ y) g.mem
  have low := v.pairing.inner_le_pairing (P₀ y) (t • y)
  rw [CatZeroCone.inner_smul_right,CatZeroCone.inner_comm _ y] at low
  have reach := (le_div_iff₀' (NNReal.coe_pos.mpr ht)).mpr low
  rw [dist_sq_eq]
  linarith only [reach.trans h,g.apply_self_eq_norm_sq]

end JetGeometry
