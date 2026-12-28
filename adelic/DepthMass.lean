import MeanError
import Lib.NumberField.Prime.Large

/-!
# Where can accurate representatives occur?

Each place can have its own representative. Above
any positive depth, the total weight of places with
error below a fixed threshold has a uniform bound.
The threshold must be below the distance to the
cone of height zero.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology Finset
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "K₀" => (Set.ofPred (fun z : X => HeightLE z 0))
local notation "P₀" y:max => gradientOn K₀ (fun z => ⟪y,z⟫)
local notation "loss(" v "," r "," z "," y ")" =>
  (HeightOneSpectrum.normalizedLogNorm v *
    Real.sqrt (2 * BusemannPairing.defect (HeightOneSpectrum.pairing v) (r • z) (r • y)))

theorem single_error_threshold {y : X} (hy : y ∈ closure {u : X | ∃ a, HeightLE u a})
    {b : ℝ} (hb : b < dist y (P₀ y)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (v : V) (r : ℝ≥0) (z : X), HeightLE z 0 →
      M ≤ v.normalizedLogNorm * r → b * (v.normalizedLogNorm * r) < loss(v,r,z,y) := by
  by_contra! bad
  have ex (i : ℝ) := bad (max i 1) (by positivity)
  choose v r z hz high low using ex
  have many : Tendsto (fun i => weight {v i} (fun _ => r i)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun i : ℝ => i) ?_ tendsto_id
    intro i
    simpa only [weight,sum_singleton] using (le_max_left i 1).trans (high i)
  have few : Tendsto (fun i => (↑(1 : ℕ) : ℝ) / weight {v i} (fun _ => r i))
      atTop (𝓝 0) := many.const_div_atTop _
  have lower := mean_error_lower (fun i => {v i}) (fun i _ => r i) (fun _ => 1)
    (fun _ _ => 0) (fun i _ => z i) hy (fun i _ => hz i) many few hb
  obtain ⟨i,hi⟩ := lower.exists
  simp only [sum_singleton,weight] at hi
  exact (low i).not_gt ((lt_div_iff₀ ((lt_of_lt_of_le zero_lt_one (le_max_right i 1)).trans_le
    (high i))).mp hi)

theorem depth_mass_bound {y : X} (hy : y ∈ closure {u : X | ∃ a, HeightLE u a})
    {b : ℝ} (bp : 0 < b) (hb : b < dist y (P₀ y)) {d : ℝ≥0} (hd : 0 < d) :
    ∃ C : ℝ, ∀ (s : Finset V) (t : V → ℝ≥0) (z : V → X), (∀ v ∈ s, HeightLE (z v) 0) →
      b * weight (s.filter (fun v => d ≤ t v)) t ≤
        (∑ v ∈ s, loss(v,t v,z v,y)) + C := by
  classical
  obtain ⟨M,pos,cut⟩ := single_error_threshold hy hb
  have lim : Tendsto (fun v : V => v.normalizedLogNorm * (d:ℝ)) cofinite atTop :=
    HeightOneSpectrum.tendsto_normalizedLogNorm.atTop_mul_const (NNReal.coe_pos.mpr hd)
  have fin : Set.Finite {v : V | ¬ M ≤ v.normalizedLogNorm * (d:ℝ)} :=
    lim.eventually (eventually_ge_atTop M)
  let e := fin.toFinset
  refine ⟨∑ _v ∈ e, b * M,fun s t z hz => ?_⟩
  let a := s.filter fun v => d ≤ t v
  have each (v : V) (hv : v ∈ a) :
      b * (v.normalizedLogNorm * t v) ≤ loss(v,t v,z v,y) + if v ∈ e then b * M else 0 := by
    obtain ⟨vs,dt⟩ := mem_filter.mp hv
    by_cases h : M ≤ v.normalizedLogNorm * t v
    · exact (cut v (t v) (z v) (hz v vs) h).le.trans (le_add_of_nonneg_right
        (ite_nonneg (mul_nonneg bp.le pos.le) le_rfl))
    have mem : v ∈ e := fin.mem_toFinset.mpr (fun hm => h (le_trans hm
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr dt) v.normalizedLogNorm_pos.le)))
    simp only [mem, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (not_le.mp h).le bp.le).trans
      (le_add_of_nonneg_left (mul_nonneg v.normalizedLogNorm_pos.le (Real.sqrt_nonneg _)))
  rw [weight,Finset.mul_sum]
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib,← sum_filter]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun v _ _ => mul_nonneg v.normalizedLogNorm_pos.le (Real.sqrt_nonneg _)))
    (sum_le_sum_of_subset_of_nonneg (fun v hv => (mem_filter.mp hv).2)
      (fun _ _ _ => mul_nonneg bp.le pos.le))

theorem depth_mass_vanishes {ι : Type*} {l : Filter ι} (s : ι → Finset V) (t : ι → V → ℝ≥0)
    (z : ι → V → X) {y : X} (hy : y ∈ closure {u : X | ∃ a, HeightLE u a})
    (outside : ¬ HeightLE y 0) (hz : ∀ i, ∀ v ∈ s i, HeightLE (z i v) 0)
    (large : Tendsto (fun i => weight (s i) (t i)) l atTop)
    (small : Tendsto (fun i => (∑ v ∈ s i, loss(v,t i v,z i v,y)) / weight (s i) (t i)) l (𝓝 0))
    {d : ℝ≥0} (hd : 0 < d) :
    Tendsto (fun i => weight ((s i).filter (fun v => d ≤ t i v)) (t i) / weight (s i) (t i))
      l (𝓝 0) := by
  have pos : 0 < dist y (P₀ y) := dist_pos.mpr (fun eq =>
    outside (eq.symm ▸ (show HeightLE (P₀ y) 0 from (nearest_zero_gradient y).mem)))
  obtain ⟨b,bp,hb⟩ := exists_between pos
  obtain ⟨C,cap⟩ := depth_mass_bound hy bp hb hd
  have upper := ((small.add (large.const_div_atTop C)).div_const b)
  rw [zero_add,zero_div] at upper
  refine squeeze_zero (fun i => div_nonneg (weight_nonneg ..) (weight_nonneg ..)) ?_ upper
  intro i
  rw [le_div_iff₀' bp,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (cap (s i) (t i) (z i) (hz i)) (weight_nonneg ..)

theorem fixed_depth_error_lower {ι : Type*} {l : Filter ι} (s : ι → Finset V)
    (t : ι → V → ℝ≥0) (z : ι → V → X) {y : X}
    (hy : y ∈ closure {u : X | ∃ a, HeightLE u a}) (hz : ∀ i, ∀ v ∈ s i, HeightLE (z i v) 0)
    (large : Tendsto (fun i => weight (s i) (t i)) l atTop)
    {d : ℝ≥0} (hd : 0 < d) (deep : ∀ᶠ i in l, ∀ v ∈ s i, d ≤ t i v)
    {b : ℝ} (hb : b < dist y (P₀ y)) :
    ∀ᶠ i in l, b < (∑ v ∈ s i, loss(v,t i v,z i v,y)) / weight (s i) (t i) := by
  rcases lt_or_ge b 0 with neg | hn
  · exact .of_forall fun i => neg.trans_le (div_nonneg (sum_nonneg fun v _ =>
      mul_nonneg v.normalizedLogNorm_pos.le (Real.sqrt_nonneg _)) (weight_nonneg _ _))
  obtain ⟨c,bc,ch⟩ := exists_between hb
  obtain ⟨C,cap⟩ := depth_mass_bound hy (hn.trans_lt bc) ch hd
  filter_upwards [deep,large.eventually (eventually_gt_atTop 0),
    (large.const_div_atTop C).eventually_lt_const (sub_pos.mpr bc)] with i h pos small
  have le := cap (s i) (t i) (z i) (hz i)
  rw [filter_true_of_mem h] at le
  have less := (div_lt_iff₀ pos).mp small
  rw [lt_div_iff₀ pos]
  linarith only [less,le]

end JetGeometry
