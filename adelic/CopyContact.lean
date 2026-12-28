import CenteredCopyLimit

/-!
# A contact lower bound near a prescribed pair

Use the even copy for the original pair. Add one period
and one residue on the odd copy. The inner product separates.
The local pairing has a one-sided bound because the two
parts of the reference both have height zero.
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

theorem copies_contact (v : V) (z d y x : X)
    [IsCentered z] [IsCentered d] [IsCentered y] [IsCentered x]
    (hd : HeightLE d 0) (hx : HeightLE x 0) (t : ℝ≥0)
    (same : v.pairing.SamePairing (t • (c₁ • y)) (t • (c₁ • x))) :
    v.normalizedLogNorm * ((t:ℝ) * (‖y‖ ^ 2 - ⟪y,x⟫)) ≤
      contact v (c₀ • z ∔ c₁ • y) (c₀ • d ∔ c₁ • x) t := by
  let w := c₀ • z ∔ c₁ • y
  have da : HeightLE (t • (c₀ • d)) 0 := by simpa using (copy_height_zero hd 0).smul t
  have xb : HeightLE (t • (c₁ • x)) 0 := by simpa using (copy_height_zero hx 1).smul t
  have gain := v.pairing.pair_add_inner_le_pair_coneAdd_of_pair_le w
    (x := t • (c₁ • x)) (w := t • (c₀ • d)) (by rw [no_contact da xb,one_mul])
  rw [one_mul,coneAdd_comm (t • (c₁ • x)),← same] at gain
  have lo := (add_le_add_left (v.pairing.inner_le_pairing w (t • (c₁ • y)))
    ⟪t • (c₀ • d),w⟫).trans gain
  have first : ⟪w,c₁ • y⟫ = ‖y‖ ^ 2 := by
    rw [show w = c₁ • y ∔ c₀ • z from coneAdd_comm ..,CatZeroCone.inner_comm,
      inner_self_coneAdd, CatZeroCone.inner_comm _ (c₀ • z),centered_orthogonal,
      norm_group_smul,add_zero]
  have second : ⟪z,d⟫ ≤ ⟪c₀ • d,w⟫ := by
    simpa [centered_orthogonal,inner_group_smul,CatZeroCone.inner_comm d z] using
      inner_add_inner_le (c₀ • d) (c₀ • z) (c₁ • y)
  rw [CatZeroCone.inner_smul_right,first,CatZeroCone.inner_smul_left] at lo
  rw [contact,CatZeroCone.inner_smul_right,copies_inner,smul_coneAdd]
  apply mul_le_mul_of_nonneg_left _ v.normalizedLogNorm_pos.le
  linarith only [lo,mul_le_mul_of_nonneg_left second t.coe_nonneg]

variable (X) in
theorem independent_period (v : V) (t : ℝ≥0) :
    ∃ y x : X, IsCentered y ∧ IsCentered x ∧ HeightLE x 0 ∧
      ‖y‖ ^ 2 = Real.log v.p ∧ ‖x‖ ^ 2 = Real.log v.p ∧
      ⟪y,x⟫ ≤ Real.log v.p / 2 ∧
      v.pairing.SamePairing (t • (c₁ • y)) (t • (c₁ • x)) := by
  obtain ⟨E,R,hu,hr,hx,many⟩ := period_gap X v
  obtain ⟨n,hn⟩ := exists_nat_ge t
  obtain ⟨y,cy,hy,ny,small,same⟩ := many n
  have nx : ‖info X R‖ ^ 2 = Real.log v.p := by
    simpa [Nat.card_fun] using (hr.norm_info_sq (X := X))
  have norm := (sq_eq_sq₀ (CatZeroCone.norm_nonneg _) (CatZeroCone.norm_nonneg _)).mp (ny.trans nx.symm)
  have ht := shallower (v := v) norm (s := n) (by rw [← same,self_ray,norm]) hn
  obtain ⟨D,hD⟩ := (hu.dependsOnFinite.eventually_smul_eq (indexCopy 1)).exists
  let j := relabelOn (indexCopy 1) D
  have cy' : j • y = c₁ • y :=
    isSymmetryAction_ofConst.smul_eq_copy hu.dependsOnFinite hD y cy.mem hy
  have cx' : j • info X R = c₁ • info X R :=
    isSymmetryAction_ofConst.smul_eq_copy hu.dependsOnFinite hD _ IsCentered.mem hx
  refine ⟨y,info X R,cy,inferInstance,heightLE_info_zero R,ny,nx,small,?_⟩
  rw [← cy',← cx']
  exact move_period v j t ht

end JetGeometry
