import DepthMass

/-!
# A series test for accurate local representatives

At each place use the best representative of height
zero. Maximize the difference between a specified
error allowance and the cost over all depths. The sum
of these differences controls all finite samples.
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
local notation "R₀" v:max t:max y:max =>
  gradientOn K₀ (fun z => BusemannPairing.pair (HeightOneSpectrum.pairing v) z (t • y) / ((t : ℝ≥0) : ℝ))
local notation "loss(" v "," r "," z "," y ")" =>
  (HeightOneSpectrum.normalizedLogNorm v *
    Real.sqrt (2 * BusemannPairing.defect (HeightOneSpectrum.pairing v) (r • z) (r • y)))
local notation "gain(" v "," r "," b "," y ")" =>
  (b * (HeightOneSpectrum.normalizedLogNorm v * ((r : ℝ≥0) : ℝ)) - loss(v,r,R₀ v r y,y))

theorem local_error_value (v : V) (r : ℝ≥0) (y : X) :
    loss(v,r,R₀ v r y,y) =
      v.normalizedLogNorm * r * Real.sqrt (‖y‖ ^ 2 - ‖R₀ v r y‖ ^ 2) := by
  rcases eq_or_lt_of_le (show 0 ≤ r by positivity) with eq | pos
  · subst r
    simp [BusemannPairing.defect,BusemannPairing.zero_right]
  rw [local_defect v pos,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq r.coe_nonneg,mul_assoc]

theorem local_error_best (v : V) (r : ℝ≥0) (y : X) {z : X} (hz : HeightLE z 0) :
    loss(v,r,R₀ v r y,y) ≤ loss(v,r,z,y) := by
  rcases eq_or_lt_of_le (show 0 ≤ r by positivity) with eq | pos
  · subst r
    simp
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) v.normalizedLogNorm_pos.le
  rw [local_defect v pos]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (sq_nonneg _)) (local_minimum v pos y hz)

theorem error_gain_bounded {y : X} (hy : y ∈ closure {u : X | ∃ a, HeightLE u a})
    {b : ℝ} (bp : 0 < b) (hb : b < dist y (P₀ y)) (v : V) :
    BddAbove (Set.range (fun r : ℝ≥0 => gain(v,r,b,y))) := by
  obtain ⟨M,pos,cut⟩ := single_error_threshold hy hb
  refine ⟨b * M,Set.forall_mem_range.mpr fun r => ?_⟩
  rcases le_total M (v.normalizedLogNorm * r) with h | h
  · exact (sub_nonpos.mpr (cut v r _ (local_zero_gradient v r y).mem h).le).trans
      (mul_nonneg bp.le pos.le)
  exact (sub_le_self _ (mul_nonneg v.normalizedLogNorm_pos.le (Real.sqrt_nonneg _))).trans
    (mul_le_mul_of_nonneg_left h bp.le)

theorem error_series_bound {y : X} (hy : y ∈ closure {u : X | ∃ a, HeightLE u a})
    {b : ℝ} (bp : 0 < b) (hb : b < dist y (P₀ y))
    (finite : Summable (fun v : V => ⨆ r : ℝ≥0, gain(v,r,b,y)))
    (s : Finset V) (t : V → ℝ≥0) (z : V → X) (hz : ∀ v ∈ s, HeightLE (z v) 0) :
    b * weight s t - (∑ v ∈ s, loss(v,t v,z v,y)) ≤ ∑' v : V, ⨆ r : ℝ≥0, gain(v,r,b,y) := by
  have bound := error_gain_bounded hy bp hb
  rw [weight,Finset.mul_sum,← sum_sub_distrib]
  refine le_trans (sum_le_sum fun v hv => ?_) (finite.sum_le_tsum s fun v _ => ?_)
  · refine le_trans (sub_le_sub_left (local_error_best v (t v) y (hz v hv)) _) ?_
    exact le_ciSup (bound v) (t v)
  · refine le_trans ?_ (le_ciSup (bound v) 0)
    rw [local_error_value]
    simp

theorem error_series_samples {y : X} {b : ℝ} (bp : 0 < b)
    (infinite : ¬ Summable (fun v : V => ⨆ r : ℝ≥0, gain(v,r,b,y))) (B : ℝ) :
    ∃ (s : Finset V) (t : V → ℝ≥0), B < weight s t ∧
      (∑ v ∈ s, loss(v,t v,R₀ v (t v) y,y)) < b * weight s t := by
  have excess : ∃ (s : Finset V) (t : V → ℝ≥0), b * max B 0 < ∑ v ∈ s, gain(v,t v,b,y) := by
    by_contra! h
    apply infinite
    refine (independent_tests (f := fun v r => gain(v,r,b,y)) ?_ h).2.1
    intro v
    rw [local_error_value]
    simp
  obtain ⟨s,t,h⟩ := excess
  rw [sum_sub_distrib,← Finset.mul_sum] at h
  have nonneg : 0 ≤ ∑ v ∈ s, loss(v,t v,R₀ v (t v) y,y) :=
    sum_nonneg fun v _ => mul_nonneg v.normalizedLogNorm_pos.le (Real.sqrt_nonneg _)
  rw [← weight] at h
  refine ⟨s,t,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ bp.le
    exact (mul_le_mul_of_nonneg_left (le_max_left B 0) bp.le).trans_lt
      (h.trans_le (sub_le_self _ nonneg))
  exact sub_pos.mp ((mul_nonneg bp.le (le_max_right B 0)).trans_lt h)

theorem vanishing_error_iff {y : X} (hy : y ∈ closure {u : X | ∃ a, HeightLE u a})
    (outside : ¬ HeightLE y 0) :
    (∃ (s : ℕ → Finset V) (t : ℕ → V → ℝ≥0) (z : ℕ → V → X),
      (∀ i, ∀ v ∈ s i, HeightLE (z i v) 0) ∧
      Tendsto (fun i => weight (s i) (t i)) atTop atTop ∧
      Tendsto (fun i => (∑ v ∈ s i, loss(v,t i v,z i v,y)) / weight (s i) (t i))
        atTop (𝓝 0)) ↔
    ∀ b : ℝ, 0 < b → b < dist y (P₀ y) →
      ¬ Summable (fun v : V => ⨆ r : ℝ≥0, gain(v,r,b,y)) := by
  constructor
  · rintro ⟨s,t,z,hz,large,small⟩ b bp hb finite
    let C := ∑' v : V, ⨆ r : ℝ≥0, gain(v,r,b,y)
    have lim := small.add (large.const_div_atTop C)
    rw [zero_add] at lim
    obtain ⟨i,pos,low⟩ := ((large.eventually (eventually_gt_atTop 0)).and
      (lim.eventually_lt_const bp)).exists
    rw [← add_div,div_lt_iff₀ pos] at low
    exact low.not_ge (sub_le_iff_le_add'.mp (error_series_bound hy bp hb finite
      (s i) (t i) (z i) (hz i)))
  intro divergent
  have pos : 0 < dist y (P₀ y) := dist_pos.mpr (fun eq =>
    outside (eq.symm ▸ (show HeightLE (P₀ y) 0 from (nearest_zero_gradient y).mem)))
  let b (i : ℕ) := min (dist y (P₀ y) / 2) (1 / ((i:ℝ) + 1))
  have bp (i : ℕ) : 0 < b i := lt_min (half_pos pos) (by positivity)
  have hb (i : ℕ) : b i < dist y (P₀ y) := (min_le_left _ _).trans_lt (half_lt_self pos)
  choose s t large low using fun i => error_series_samples (bp i) (divergent _ (bp i) (hb i)) i
  refine ⟨s,t,(fun i v => R₀ v (t i v) y),fun i v _ => (local_zero_gradient v (t i v) y).mem,
    tendsto_atTop_mono (fun i => (large i).le) tendsto_natCast_atTop_atTop,?_⟩
  refine squeeze_zero (fun i => div_nonneg (sum_nonneg fun v _ =>
    mul_nonneg v.normalizedLogNorm_pos.le (Real.sqrt_nonneg _)) (weight_nonneg _ _))
    ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro i
  have hp := (Nat.cast_nonneg i).trans_lt (large i)
  exact ((div_lt_iff₀ hp).mpr (low i)).le.trans (min_le_right _ _)

end JetGeometry
