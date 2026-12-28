import RetractionDistance
import JointRetraction

/-!
# Height controls the distance to ordinary projection

Use the image itself as a test of height zero. If the
nearest point has an opposite of height zero that splits
the input, a translated test gives a stronger estimate.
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
open Finset
local notation "L₀(" s "," t "," f "," z ")" =>
  (Finset.sum s (fun v : V => (HeightOneSpectrum.normalizedLogNorm v) *
    BusemannPairing.pair (HeightOneSpectrum.pairing v) z (t v • f v)) / weight s t)
local notation "J₀(" s "," t "," f ")" => gradientOn K₀ (fun z => L₀(s,t,f,z))
local notation "D₀(" s "," t "," y ")" => J₀(s,t,(fun _ : V => y))

theorem joint_contact_gap {s : Finset V} {t : V → ℝ≥0} (pos : 0 < weight s t) (y : X) :
    weight s t * dist (D₀(s,t,y)) (P₀ y) ^ 2 ≤
      ∑ v ∈ s, contact v (D₀(s,t,y)) y (t v) := by
  let r := D₀(s,t,y)
  let p := P₀ y
  have g := joint_zero_gradient s t (fun _ => y)
  have norm := g.apply_self_eq_norm_sq
  rw [div_eq_iff pos.ne'] at norm
  have value : ⟪y,r⟫ ≤ ⟪p,r⟫ := (nearest_zero_gradient y).le_inner _ g.mem
  have reach : ‖p‖ ^ 2 ≤ ⟪r,p⟫ := by
    have hp := nearest_zero_gradient y
    refine hp.apply_self_eq_norm_sq.ge.trans (le_trans ?_ (g.le_inner _ hp.mem))
    rw [le_div_iff₀' pos,weight,sum_mul]
    refine sum_le_sum fun v _ => ?_
    rw [mul_assoc,CatZeroCone.inner_comm y]
    apply mul_le_mul_of_nonneg_left _ v.normalizedLogNorm_pos.le
    rw [← CatZeroCone.inner_smul_right]
    exact v.pairing.inner_le_pairing ..
  have calcSum : (∑ v ∈ s, contact v r y (t v)) = weight s t * (‖r‖ ^ 2 - ⟪y,r⟫) := by
    simp only [contact,CatZeroCone.inner_smul_right,CatZeroCone.inner_comm r y,
      mul_sub,Finset.sum_sub_distrib,← mul_assoc,← sum_mul]
    rw [mul_comm (weight s t) (‖r‖ ^ 2),← norm]
    rfl
  change weight s t * dist r p ^ 2 ≤ ∑ v ∈ s, contact v r y (t v)
  rw [calcSum,dist_sq_eq]
  rw [CatZeroCone.inner_comm p] at value
  exact mul_le_mul_of_nonneg_left (by linarith only [reach,value]) pos.le

theorem joint_projection_cost {s : Finset V} {t : V → ℝ≥0} (pos : 0 < weight s t)
    {y : X} {a : ℝ} (hy : HeightLE y a) :
    weight s t * dist (D₀(s,t,y)) (P₀ y) ^ 4 ≤ 2 * ‖y‖ ^ 2 * a := by
  have ha : 0 ≤ a := by simpa using (lipschitzHeight_nonneg.trans (hy 0))
  have zero : HeightLE (D₀(s,t,y)) 0 := (joint_zero_gradient s t (fun _ => y)).mem
  have h := (joint_contact_gap pos y).trans (contact_budget s t zero hy)
  rw [zero_add] at h
  have b := h.trans (mul_le_mul_of_nonneg_right (joint_zero_norm pos y) (Real.sqrt_nonneg _))
  have sq := pow_le_pow_left₀ (mul_nonneg pos.le (sq_nonneg _)) b 2
  rw [mul_pow ‖y‖,Real.sq_sqrt (by positivity)] at sq
  apply le_of_mul_le_mul_left _ pos
  linarith only [sq]

theorem split_projection_cost (v : V) {t : ℝ≥0} (ht : 0 < t) {y n : X} {a : ℝ}
    (hy : HeightLE y a) (hn : HeightLE n 0)
    (opp : IsOpposite (P₀ y) n) (split : Splits (P₀ y) n y) :
    v.normalizedLogNorm * t * (‖R₀ v t y‖ ^ 2 - ‖P₀ y‖ ^ 2) ≤ 2 * a := by
  let r := R₀ v t y
  let p := P₀ y
  let z := n ∔ r
  have hr : HeightLE r 0 := (local_zero_gradient v t y).mem
  have hz : HeightLE z 0 := by simpa [z] using hn.coneAdd hr
  have gain : (t:ℝ) * (‖r‖ ^ 2 - ‖p‖ ^ 2 + ‖z‖ ^ 2) ≤
      2 * (v.pairing.pair z (t • y) - ⟪z,t • y⟫) := by
    have support : ⟪y,z⟫ ≤ ⟪p,z⟫ := (nearest_zero_gradient y).le_inner z hz
    have offset := opp.inner_add_inner_nonpos z
    rw [CatZeroCone.inner_comm z n,show ⟪n,z⟫ = _ from inner_self_coneAdd n r,
      opp.norm_eq,CatZeroCone.inner_comm z] at offset
    have value := (nearest_zero_gradient y).apply_self_eq_norm_sq
    have neg : ⟪n,y⟫ = -‖p‖ ^ 2 := by
      rw [CatZeroCone.inner_comm,split.inner_eq_neg opp,value]
    have low := v.pairing.inner_le_pairing n (t • y)
    rw [CatZeroCone.inner_smul_right,neg] at low
    have eq := (local_zero_gradient v t y).apply_self_eq_norm_sq
    rw [div_eq_iff (NNReal.coe_pos.mpr ht).ne'] at eq
    have add : _ + _ ≤ v.pairing.pair z (t • y) := zero_superadditive v _ hn hr
    have sq : ‖z‖ ^ 2 = ‖p‖ ^ 2 + ‖r‖ ^ 2 + 2 * ⟪n,r⟫ := by
      change ‖n ∔ r‖ ^ 2 = _
      rw [norm_coneAdd_sq,opp.norm_eq]
    rw [CatZeroCone.inner_smul_right,CatZeroCone.inner_comm z,sq]
    unfold p r at *
    linarith only [add,low,eq,mul_le_mul_of_nonneg_left support t.coe_nonneg,
      mul_le_mul_of_nonneg_left offset t.coe_nonneg]
  let w := v.normalizedLogNorm * t
  have pos : 0 < w := mul_pos v.normalizedLogNorm_pos (NNReal.coe_pos.mpr ht)
  have ha : 0 ≤ a := by simpa using (lipschitzHeight_nonneg.trans (hy 0))
  have budget : contact v z y t ≤ ‖z‖ * Real.sqrt (2 * w * a) := by
    simpa [weight,w] using contact_budget {v} (fun _ => t) hz hy
  have g : w * (‖r‖ ^ 2 - ‖p‖ ^ 2 + ‖z‖ ^ 2) ≤ 2 * (‖z‖ * Real.sqrt (2 * w * a)) := by
    unfold contact at budget
    unfold w at *
    linarith only [budget,mul_le_mul_of_nonneg_left gain v.normalizedLogNorm_pos.le]
  have cancel := two_mul_le_add_sq (w * ‖z‖) (Real.sqrt (2 * w * a))
  rw [Real.sq_sqrt (by positivity)] at cancel
  change w * (‖r‖ ^ 2 - ‖p‖ ^ 2) ≤ _
  apply le_of_mul_le_mul_left _ pos
  linarith only [cancel,mul_le_mul_of_nonneg_left g pos.le]

end JetGeometry
