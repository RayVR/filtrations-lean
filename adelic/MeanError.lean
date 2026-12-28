import TargetLimit

/-!
# The recovery error for a sublinear list

The recovery estimate uses the mean of the square roots
of the local defects. Add the ordinary nearest point
to the list and choose the better target at each place.
This gives the same sharp limit for the mean error.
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
local notation "loss(" v "," r "," z "," y ")" =>
  (HeightOneSpectrum.normalizedLogNorm v *
    Real.sqrt (2 * BusemannPairing.defect (HeightOneSpectrum.pairing v) (r • z) (r • y)))

theorem clipped_defect (v : V) (t : ℝ≥0) (z y : X) :
    min gap(v,t,z,y) gap(v,t,P₀ y,y) ≤ dist y (P₀ y) * loss(v,t,z,y) := by
  have nonneg : 0 ≤ loss(v,t,z,y) :=
    mul_nonneg v.normalizedLogNorm_pos.le (Real.sqrt_nonneg _)
  have sign := mul_nonneg (dist_nonneg (x := y) (y := P₀ y)) nonneg
  rcases le_total (min gap(v,t,z,y) gap(v,t,P₀ y,y)) 0 with done | pos
  · exact done.trans sign
  have cap : gap(v,t,P₀ y,y) ≤ v.normalizedLogNorm * t * dist y (P₀ y) ^ 2 := by
    rw [dist_comm y,← contact_expansion]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two (contact_nonneg ..))
  have eq : loss(v,t,z,y) ^ 2 = v.normalizedLogNorm * t * gap(v,t,z,y) := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg zero_le_two (v.pairing.defect_nonneg ..)),
      BusemannPairing.defect,BusemannPairing.smul_left,CatZeroCone.norm_smul,CatZeroCone.norm_smul]
    ring
  apply le_of_sq_le_sq _ sign
  rw [mul_pow,eq,sq (min _ _)]
  refine (mul_le_mul (min_le_left ..) ((min_le_right ..).trans cap) pos
    (pos.trans (min_le_left ..))).trans_eq ?_
  ring

theorem mean_error_lower {ι : Type*} {l : Filter ι} (s : ι → Finset V) (t : ι → V → ℝ≥0)
    (k : ι → ℕ) (c : ∀ i, V → Fin (k i)) (z : ∀ i, Fin (k i) → X) {y : X}
    (hy : y ∈ closure {u : X | ∃ a, HeightLE u a}) (hz : ∀ i j, HeightLE (z i j) 0)
    (large : Tendsto (fun i => weight (s i) (t i)) l atTop)
    (few : Tendsto (fun i => (k i:ℝ) / weight (s i) (t i)) l (𝓝 0))
    {b : ℝ} (hb : b < dist y (P₀ y)) :
    ∀ᶠ i in l, b < (∑ v ∈ s i, loss(v,t i v,z i (c i v),y)) / weight (s i) (t i) := by
  rcases lt_or_ge b 0 with neg | hn
  · exact .of_forall fun i => neg.trans_le (div_nonneg (sum_nonneg fun v _ =>
      mul_nonneg v.normalizedLogNorm_pos.le (Real.sqrt_nonneg _)) (weight_nonneg _ _))
  let p := P₀ y
  have pd : 0 < dist y p := hn.trans_lt hb
  let u (i : ι) : Fin (k i + 1) → X := Fin.cases p (z i)
  let a (i : ι) (v : V) : Fin (k i + 1) :=
    if gap(v,t i v,z i (c i v),y) ≤ gap(v,t i v,p,y) then (c i v).succ else 0
  have hzero (i : ι) (j : Fin (k i + 1)) : HeightLE (u i j) 0 := by
    cases j using Fin.cases
    · exact (nearest_zero_gradient y).mem
    · exact hz _ _
  have little : Tendsto (fun i => ((k i + 1 : ℕ):ℝ) / weight (s i) (t i)) l (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using
      few.add (large.const_div_atTop 1)
  have below : dist y p * b < dist y (P₀ y) ^ 2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_left hb pd
  filter_upwards [list_limit_lower s t (fun i => k i + 1) a u hy hzero large little below]
    with i cost
  apply lt_of_mul_lt_mul_left _ pd.le
  refine cost.trans_le ?_
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun v _ => ?_) (weight_nonneg _ _)
  have eq : gap(v,t i v,u i (a i v),y) = min gap(v,t i v,z i (c i v),y) gap(v,t i v,p,y) := by
    unfold a
    split
    · rename_i positive
      rw [min_eq_left positive]
      rfl
    rename_i negative
    rw [min_eq_right (le_of_not_ge negative)]
    rfl
  rw [eq]
  exact clipped_defect v _ _ _

theorem mean_error_limit {ι : Type*} {l : Filter ι} (s : ι → Finset V) (t : ι → V → ℝ≥0)
    (k : ι → ℕ) (c : ∀ i, V → Fin (k i)) (z : ∀ i, Fin (k i) → X) {y : X}
    (hy : y ∈ closure {u : X | ∃ a, HeightLE u a}) (hz : ∀ i j, HeightLE (z i j) 0)
    (large : Tendsto (fun i => weight (s i) (t i)) l atTop)
    (few : Tendsto (fun i => (k i:ℝ) / weight (s i) (t i)) l (𝓝 0))
    (compare : ∀ᶠ i in l, (∑ v ∈ s i, loss(v,t i v,z i (c i v),y)) ≤
      ∑ v ∈ s i, loss(v,t i v,P₀ y,y)) :
    Tendsto (fun i => (∑ v ∈ s i, loss(v,t i v,z i (c i v),y)) /
      weight (s i) (t i)) l (𝓝 (dist y (P₀ y))) := by
  refine tendsto_order.mpr ⟨fun _ => mean_error_lower s t k c z hy hz large few,fun b hb => ?_⟩
  filter_upwards [large.eventually (eventually_gt_atTop 0),compare] with i pos test
  refine lt_of_le_of_lt ((div_le_iff₀' pos).mpr (test.trans ?_)) hb
  rw [weight,sum_mul]
  refine sum_le_sum fun v _ => ?_
  have bound := v.pairing.defect_le_dist_sq (t i v • P₀ y) (t i v • y)
  rw [one_mul,dist_smul_smul,dist_comm _ y] at bound
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (t i v).coe_nonneg dist_nonneg,bound⟩) v.normalizedLogNorm_pos.le

end JetGeometry
