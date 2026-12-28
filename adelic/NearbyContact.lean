import CopyContact

/-!
# High contact in every neighbourhood of a centered pair

The reference remains centered and has height zero.
A common permutation places the two modified weights
near the original weights without any change of contact.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open ParabolicBundle LimitBundleFiltration ValuedModule RealFiltration RankModule
open scoped NNReal RealInnerProductSpace Matrix
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)
open EntropyCone Metric
local notation "path" => (fun u => ofConst U (X.filtration u) : _ → X)
local notation "c₀" => (Symmetry.copy 0)
local notation "c₁" => (Symmetry.copy 1)

theorem copies_at_depth (v : V) (z d : X) [IsCentered z] [IsCentered d]
    (hd : HeightLE d 0) (r t : ℝ≥0) :
    ∃ w e : X, IsCentered w ∧ IsCentered e ∧ HeightLE e 0 ∧
      dist (c₀ • z) w = (r:ℝ) * Real.sqrt (Real.log v.p) ∧
      dist (c₀ • d) e = (r:ℝ) * Real.sqrt (Real.log v.p) ∧
      v.normalizedLogNorm * ((r:ℝ) ^ 2 * (Real.log v.p / 2)) * t ≤ contact v w e t := by
  obtain ⟨y,x,cy,cx,hx,ny,nx,small,same⟩ := independent_period X v (t*r)
  have cz := copy_preserves_centering z 0
  have cd := copy_preserves_centering d 0
  have cyr := copy_preserves_centering (r • y) 1
  have cxr := copy_preserves_centering (r • x) 1
  have hx' : HeightLE (r • x) 0 := by simpa using hx.smul r
  refine ⟨c₀ • z ∔ c₁ • (r • y),c₀ • d ∔ c₁ • (r • x),inferInstance,inferInstance,
    ?_,?_,?_,?_⟩
  · simpa using (copy_height_zero hd 0).coneAdd (copy_height_zero hx' 1)
  · rw [dist_self_coneAdd,norm_group_smul,CatZeroCone.norm_smul,← ny,
      Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
  · rw [dist_self_coneAdd,norm_group_smul,CatZeroCone.norm_smul,← nx,
      Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
  have action : v.pairing.SamePairing (t • (c₁ • (r • y))) (t • (c₁ • (r • x))) := by
    rw [smul_comm c₁ r,smul_comm c₁ r,← mul_smul,← mul_smul]
    exact same
  refine le_trans ?_ (copies_contact v z d (r • y) (r • x) hd hx' t action)
  rw [CatZeroCone.norm_smul,mul_pow,ny,CatZeroCone.inner_smul_smul]
  have nn := mul_nonneg (mul_nonneg v.normalizedLogNorm_pos.le t.coe_nonneg)
    (sq_nonneg (r:ℝ))
  linarith only [mul_le_mul_of_nonneg_left small nn]

theorem nearby_contact (v : V) (z d : X) [IsCentered z] [IsCentered d]
    (hd : HeightLE d 0) {ε : ℝ} (pos : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ≥0,
      ∃ w e : X, IsCentered w ∧ IsCentered e ∧ HeightLE e 0 ∧
        dist z w < ε ∧ dist d e < ε ∧ a * t ≤ contact v w e t := by
  obtain ⟨r,rp,small⟩ := exists_pos_mul_lt (half_pos pos) (Real.sqrt (Real.log v.p))
  lift r to ℝ≥0 using rp.le
  have log : 0 < Real.log v.p := Real.log_pos (by exact_mod_cast v.prime_p.one_lt)
  refine ⟨_,mul_pos v.normalizedLogNorm_pos (mul_pos (pow_pos rp 2) (half_pos log)),?_⟩
  intro t
  obtain ⟨w,e,cw,ce,he,dw,de,hit⟩ := copies_at_depth v z d hd r t
  obtain ⟨D,dz,dd⟩ := ((Metric.tendsto_nhds.mp (centered_copy_limit z 0) _ (half_pos pos)).and
    (Metric.tendsto_nhds.mp (centered_copy_limit d 0) _ (half_pos pos))).exists
  let g := relabelOn (indexCopy 0) D
  refine ⟨g⁻¹ • w,g⁻¹ • e,inferInstance,inferInstance,perm_height_zero he _,?_,?_,?_⟩
  · rw [← dist_smul g,smul_inv_smul]
    exact (dist_triangle _ (c₀ • z) _).trans_lt (by linarith only [dz,dw,small])
  · rw [← dist_smul g,smul_inv_smul]
    exact (dist_triangle _ (c₀ • d) _).trans_lt (by linarith only [dd,de,small])
  rwa [perm_contact]

end JetGeometry
