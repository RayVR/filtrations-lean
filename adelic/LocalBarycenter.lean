import RetractionLimit

/-!
# Recovery from different local representatives

For data of height zero the joint gradient is the
ordinary weighted Fréchet mean. A bound on the local
defects suffices for recovery of the nearest point
to a common input. The representatives can differ.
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
local notation "E₀(" s "," t "," f "," z ")" =>
  (Finset.sum s (fun v : V =>
    HeightOneSpectrum.normalizedLogNorm v * ((t v : ℝ≥0) : ℝ) * dist (f v) z ^ 2))

theorem joint_minimum (s : Finset V) (t : V → ℝ≥0) (f : V → X) {z : X} (hz : HeightLE z 0) :
    let b := J₀(s,t,f)
    let E (u : X) := ‖u‖ ^ 2 - 2 * L₀(s,t,f,u)
    E b + dist b z ^ 2 ≤ E z := by
  intro b E
  have g := joint_zero_gradient s t f
  unfold E b
  rw [dist_sq_eq,g.apply_self_eq_norm_sq]
  linarith only [g.le_inner z hz]

theorem joint_mean_energy {s : Finset V} {t : V → ℝ≥0} {f : V → X}
    (pos : 0 < weight s t) (hf : ∀ v ∈ s, HeightLE (f v) 0)
    {z : X} (hz : HeightLE z 0) :
    E₀(s,t,f,z) = (∑ v ∈ s, v.normalizedLogNorm * t v * ‖f v‖ ^ 2) +
      weight s t * (‖z‖ ^ 2 - 2 * L₀(s,t,f,z)) := by
  rw [mul_sub,mul_left_comm (weight s t) 2,mul_div_cancel₀ _ pos.ne']
  unfold weight
  rw [sum_mul,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have same : v.pairing.pair z (t v • f v) = ⟪z,t v • f v⟫ := by
    have le : contact v z (f v) (t v) ≤ 0 := by
      simpa using contact_budget {v} (fun _ => t v) hz (hf v hv)
    exact (sub_nonpos.mp (nonpos_of_mul_nonpos_right le v.normalizedLogNorm_pos)).antisymm
      (v.pairing.inner_le_pairing ..)
  rw [same,CatZeroCone.inner_smul_right,dist_sq_eq,CatZeroCone.inner_comm z]
  ring

theorem joint_mean_variance {s : Finset V} {t : V → ℝ≥0} {f : V → X}
    (pos : 0 < weight s t) (hf : ∀ v ∈ s, HeightLE (f v) 0)
    {z : X} (hz : HeightLE z 0) :
    E₀(s,t,f,J₀(s,t,f)) + weight s t * dist (J₀(s,t,f)) z ^ 2 ≤ E₀(s,t,f,z) := by
  rw [joint_mean_energy pos hf (joint_zero_gradient s t f).mem,joint_mean_energy pos hf hz,
    add_assoc,← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (joint_minimum s t f hz) pos.le)

theorem joint_mean_unique {s : Finset V} {t : V → ℝ≥0} {f : V → X}
    (pos : 0 < weight s t) (hf : ∀ v ∈ s, HeightLE (f v) 0)
    (z : X) : E₀(s,t,f,z) ≤ E₀(s,t,f,J₀(s,t,f)) ↔ z = J₀(s,t,f) := by
  refine ⟨fun hz => ?_,fun eq => by rw [eq]⟩
  have h := joint_mean_variance pos hf (nearest_zero_gradient z).mem
  have proj : E₀(s,t,f,P₀ z) + weight s t * dist z (P₀ z) ^ 2 ≤ E₀(s,t,f,z) := by
    rw [weight,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    rw [← mul_add,dist_comm (f v),dist_comm (f v) z,add_comm]
    exact mul_le_mul_of_nonneg_left (zero_pythagoras z (hf v hv))
      (mul_nonneg v.normalizedLogNorm_pos.le (t v).coe_nonneg)
  have both : dist z (P₀ z) ^ 2 + dist (J₀(s,t,f)) (P₀ z) ^ 2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ pos
    linarith only [hz,h,proj]
  have zero : (dist z (P₀ z) + dist (J₀(s,t,f)) (P₀ z)) ^ 2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    linarith only [both,sq_nonneg (dist z (P₀ z) - dist (J₀(s,t,f)) (P₀ z))]
  exact dist_eq_zero.mp (le_antisymm ((dist_triangle_right z (J₀(s,t,f)) (P₀ z)).trans
    (sq_eq_zero_iff.mp zero).le) dist_nonneg)

theorem joint_recovery {ι : Type*} {l : Filter ι} (S : ι → Finset V) (d : ι → V → ℝ≥0)
    (u : ι → V → X) {y : X} (hy : y ∈ closure {z : X | ∃ a, HeightLE z a})
    (large : Tendsto (fun i => weight (S i) (d i)) l atTop)
    (small : Tendsto (fun i => (∑ v ∈ S i, v.normalizedLogNorm *
      Real.sqrt (2 * v.pairing.defect (d i v • u i v) (d i v • y))) /
      weight (S i) (d i)) l (𝓝 0)) :
    Tendsto (fun i => J₀(S i,d i,u i)) l (𝓝 (P₀ y)) := by
  apply tendsto_of_tendsto_of_dist (joint_limit_closure S d large hy)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    (.of_forall fun _ => dist_nonneg)
    (.of_forall fun i => by rw [dist_comm]; exact joint_zero_defect _ _ _ _)

theorem mean_distance_bound {s : Finset V} {t : V → ℝ≥0} {f : V → X} {b y : X} {a : ℝ}
    (pos : 0 < weight s t) (hf : ∀ v ∈ s, HeightLE (f v) 0)
    (best : ∀ z : X, E₀(s,t,f,b) ≤ E₀(s,t,f,z)) (hy : HeightLE y a) :
    dist b (P₀ y) ≤
      (∑ v ∈ s, v.normalizedLogNorm *
        Real.sqrt (2 * v.pairing.defect (t v • f v) (t v • y))) / weight s t +
      Real.sqrt (Real.sqrt (2 * ‖y‖ ^ 2 * a / weight s t)) := by
  have eq := (joint_mean_unique pos hf b).mp (best _)
  rw [eq]
  refine (dist_triangle _ (D₀(s,t,y)) _).trans
    (add_le_add (joint_zero_defect s t f (fun _ => y)) ?_)
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul,le_div_iff₀' pos]
  exact joint_projection_cost pos hy

/-- Approximate local representatives suffice. Only the sum of the
weighted depths must tend to infinity. The objective for the means
uses ordinary distances and has no height constraint. -/
theorem recovery_by_means {ι : Type*} {l : Filter ι} (S : ι → Finset V) (d : ι → V → ℝ≥0)
    (u : ι → V → X) (b : ι → X) {y : X} (hy : y ∈ closure {z : X | ∃ a, HeightLE z a})
    (zero : ∀ i, ∀ v ∈ S i, HeightLE (u i v) 0)
    (best : ∀ i, ∀ z : X, E₀(S i,d i,u i,b i) ≤ E₀(S i,d i,u i,z))
    (large : Tendsto (fun i => weight (S i) (d i)) l atTop)
    (small : Tendsto (fun i => (∑ v ∈ S i, v.normalizedLogNorm *
      Real.sqrt (2 * v.pairing.defect (d i v • u i v) (d i v • y))) /
      weight (S i) (d i)) l (𝓝 0)) :
    ∃ p : X, HeightLE p 0 ∧ (∀ z : X, HeightLE z 0 → dist y p ≤ dist y z) ∧
      Tendsto b l (𝓝 p) := by
  refine ⟨P₀ y,(nearest_zero_gradient y).mem,fun z hz => ?_,?_⟩
  · exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (zero_pythagoras y hz)) dist_nonneg
  refine (joint_recovery S d u hy large small).congr' ?_
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with i hi
  exact ((joint_mean_unique hi (zero i) (b i)).mp (best i _)).symm

end JetGeometry
