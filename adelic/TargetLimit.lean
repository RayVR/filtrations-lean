import TargetStability

/-!
# Sublinear lists cannot improve the limit

Approximate the local action of one fixed point at
many places. Choose k points of height zero and assign
one of them to each place. Both choices may change with
the sample. If k is sublinear in total weight, the best
limiting mean defect is the squared distance to the
cone of height zero.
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
local notation "gap(" v "," r "," z "," y ")" =>
  (HeightOneSpectrum.normalizedLogNorm v *
    (((r : ℝ≥0) : ℝ) * (‖z‖ ^ 2 + ‖y‖ ^ 2) -
      2 * BusemannPairing.pair (HeightOneSpectrum.pairing v) z (r • y)))

theorem list_limit_lower {ι : Type*} {l : Filter ι} (s : ι → Finset V) (t : ι → V → ℝ≥0)
    (k : ι → ℕ) (c : ∀ i, V → Fin (k i)) (z : ∀ i, Fin (k i) → X) {y : X}
    (hy : y ∈ closure {u : X | ∃ a, HeightLE u a}) (hz : ∀ i j, HeightLE (z i j) 0)
    (large : Tendsto (fun i => weight (s i) (t i)) l atTop)
    (few : Tendsto (fun i => (k i:ℝ) / weight (s i) (t i)) l (𝓝 0))
    {b : ℝ} (hb : b < dist y (P₀ y) ^ 2) :
    ∀ᶠ i in l, b < (∑ v ∈ s i, gap(v,t i v,z i (c i v),y)) / weight (s i) (t i) := by
  let h (u : X) := (1 + 2 * dist y u) * b + dist y u * (‖y‖ + ‖u‖ + 1 + 2 * ‖y‖ ^ 2)
  have ch : Continuous h := by
    unfold h
    simp only [CatZeroCone.norm_def]
    fun_prop
  have cp : Continuous (fun u : X => P₀ u) :=
    (LipschitzWith.mk_one (fun u w => zero_projection_dist u w)).continuous
  have good : ∀ᶠ u in 𝓝 y, h u < dist u (P₀ u) ^ 2 :=
    (ch.tendsto y).eventually_lt ((continuous_id.dist cp).pow 2 |>.tendsto y)
      (by simpa [h] using hb)
  obtain ⟨u,⟨a,hu⟩,strict⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually good).exists
  have rate := few.const_mul (2 * a)
  have lim := (tendsto_const_nhds (x := h u) |>.add
    (rate.sqrt.const_mul (2 * ‖P₀ u‖))).add rate
  simp only [mul_zero,Real.sqrt_zero,add_zero] at lim
  filter_upwards [large.eventually (eventually_gt_atTop 0),lim.eventually_lt_const strict]
    with i pos small
  have low := list_comparison pos (c i) (hz i) y hu
  rw [Fintype.card_fin] at low
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ 1 + 2 * dist y u by positivity)
  unfold h at small
  linarith only [small,low]

theorem list_limit {ι : Type*} {l : Filter ι} (s : ι → Finset V) (t : ι → V → ℝ≥0)
    (k : ι → ℕ) (c : ∀ i, V → Fin (k i)) (z : ∀ i, Fin (k i) → X) {y : X}
    (hy : y ∈ closure {u : X | ∃ a, HeightLE u a}) (hz : ∀ i j, HeightLE (z i j) 0)
    (large : Tendsto (fun i => weight (s i) (t i)) l atTop)
    (few : Tendsto (fun i => (k i:ℝ) / weight (s i) (t i)) l (𝓝 0))
    (compare : ∀ᶠ i in l, (∑ v ∈ s i, gap(v,t i v,z i (c i v),y)) ≤
      ∑ v ∈ s i, gap(v,t i v,P₀ y,y)) :
    Tendsto (fun i => (∑ v ∈ s i, gap(v,t i v,z i (c i v),y)) /
      weight (s i) (t i)) l (𝓝 (dist y (P₀ y) ^ 2)) := by
  refine tendsto_order.mpr ⟨fun _ => list_limit_lower s t k c z hy hz large few,fun b hb => ?_⟩
  filter_upwards [large.eventually (eventually_gt_atTop 0),compare] with i pos test
  exact lt_of_le_of_lt ((div_le_iff₀' pos).mpr (test.trans (single_target_upper _ _ _))) hb

end JetGeometry
