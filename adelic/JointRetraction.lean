import ZeroRetraction

/-!
# One gradient for a family of local inputs

At each place choose a point and a depth. Minimize
the weighted sum of the local defects over one point
of height zero. The distance between two minimizers
is at most the weighted mean of the input distances.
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

theorem joint_zero_gradient (s : Finset V) (t : V → ℝ≥0) (f : V → X) :
    IsGradientOn K₀ (fun z => L₀(s,t,f,z)) (J₀(s,t,f)) := by
  apply gradient_on_zero (C := (∑ v ∈ s, v.normalizedLogNorm * ‖t v • f v‖) / weight s t)
  · exact (continuous_finsetSum _ fun v _ =>
      (v.pairing.continuous_pair _).const_mul _).div_const _
  · intro z
    rw [div_mul_eq_mul_div,sum_mul]
    apply div_le_div_of_nonneg_right _ (weight_nonneg s t)
    refine sum_le_sum fun v _ => ?_
    have b := (le_abs_self _).trans (v.pairing.abs_pair_le z (t v • f v))
    rw [one_mul] at b
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left b v.normalizedLogNorm_pos.le
  · intro c z
    simp only [BusemannPairing.smul_left,← mul_div_assoc,Finset.mul_sum,mul_left_comm]
  intro z w hz hw
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (weight_nonneg s t)
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (zero_superadditive v _ hz hw) v.normalizedLogNorm_pos.le

theorem joint_zero_defect (s : Finset V) (t : V → ℝ≥0) (f g : V → X) :
    dist (J₀(s,t,f)) (J₀(s,t,g)) ≤
      (∑ v ∈ s, v.normalizedLogNorm *
        Real.sqrt (2 * v.pairing.defect (t v • f v) (t v • g v))) / weight s t := by
  apply (joint_zero_gradient s t f).dist_le_of_lipschitz_sub (joint_zero_gradient s t g)
  · rw [← sub_div,← sub_div,← sub_div,div_mul_eq_mul_div,
      ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,sum_mul]
    apply div_le_div_of_nonneg_right _ (weight_nonneg s t)
    refine sum_le_sum fun v _ => ?_
    have h := v.pairing.sub_sub_le_sqrt (J₀(s,t,f)) (J₀(s,t,g)) (t v • f v) (t v • g v)
    rw [one_mul] at h
    linarith only [mul_le_mul_of_nonneg_left h v.normalizedLogNorm_pos.le]
  exact div_nonneg (sum_nonneg fun v _ =>
    mul_nonneg v.normalizedLogNorm_pos.le (Real.sqrt_nonneg _)) (weight_nonneg s t)

theorem joint_zero_stability (s : Finset V) (t : V → ℝ≥0) (f g : V → X) :
    dist (J₀(s,t,f)) (J₀(s,t,g)) ≤
      (∑ v ∈ s, v.normalizedLogNorm * t v * dist (f v) (g v)) / weight s t := by
  refine (joint_zero_defect s t f g).trans (div_le_div_of_nonneg_right
    (sum_le_sum fun v _ => ?_) (weight_nonneg s t))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ v.normalizedLogNorm_pos.le
  have h := v.pairing.defect_le_dist_sq (t v • f v) (t v • g v)
  rw [one_mul,dist_smul_smul] at h
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (t v).coe_nonneg dist_nonneg,h⟩

theorem joint_zero_dist {s : Finset V} {t : V → ℝ≥0} (pos : 0 < weight s t) (y u : X) :
    dist (D₀(s,t,y)) (D₀(s,t,u)) ≤ dist y u := by
  have h := joint_zero_stability s t (fun _ => y) (fun _ => u)
  rw [← sum_mul,show (∑ v ∈ s, v.normalizedLogNorm * t v) = weight s t from rfl,
    mul_div_cancel_left₀ _ pos.ne'] at h
  exact h

theorem joint_zero_retract {s : Finset V} {t : V → ℝ≥0} (pos : 0 < weight s t)
    {y : X} (hy : HeightLE y 0) : D₀(s,t,y) = y := by
  have full (z : X) (hz : HeightLE z 0) :
      L₀(s,t,(fun _ => y),z) = ⟪y,z⟫ := by
    have cap := contact_budget s t hz hy
    have eq := le_antisymm (show (∑ v ∈ s, contact v z y (t v)) ≤ 0 by simpa using cap)
      (sum_nonneg fun v _ => contact_nonneg v z y (t v))
    simp only [contact,CatZeroCone.inner_smul_right,CatZeroCone.inner_comm z y,
      mul_sub,Finset.sum_sub_distrib,← mul_assoc,← sum_mul] at eq
    rw [div_eq_iff pos.ne',mul_comm ⟪y,z⟫]
    exact sub_eq_zero.mp eq
  have h : IsGradientOn K₀ (fun z => L₀(s,t,(fun _ => y),z)) y :=
    ⟨hy,fun z hz => (full z hz).le,((full y hy).trans (CatZeroCone.inner_self _)).ge⟩
  exact h.gradientOn_eq

theorem joint_zero_norm {s : Finset V} {t : V → ℝ≥0} (pos : 0 < weight s t)
    (y : X) : ‖D₀(s,t,y)‖ ≤ ‖y‖ := by
  have h := joint_zero_dist pos y 0
  rw [joint_zero_retract pos heightLE_zero,← CatZeroCone.norm_def,← CatZeroCone.norm_def] at h
  exact h

theorem joint_singleton (v : V) (t : ℝ≥0) (y : X) :
    D₀({v},(fun _ => t),y) = R₀ v t y := by
  simp only [weight,sum_singleton,mul_div_mul_left _ _ v.normalizedLogNorm_pos.ne']

end JetGeometry
