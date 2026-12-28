import Filtrations.Cone.Basic
import Filtrations.Geometry.Comparison
import Filtrations.Geometry.Modular
import Filtrations.Examples.ThreeOutcomes
import Filtrations.Information.Uniform

/-!
# When does the intrinsic flag metric admit a cone structure?

Every cone has midpoints, irrespective of its choice of apex.
For a finite ranked lattice this forces modularity. Conversely the
usual convolution gives the cone sum for every exact rank.
-/

noncomputable section
namespace Filtrations

namespace Cone
variable {P : Type*} [MetricSpace P] (c : Cone P)

/-- Halve the sum to get an exact midpoint. -/
theorem midpoint_left (x y : P) :
    dist x (c.scale (1/2) (c.add x y)) = 1/2 * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)).mp
  rw [c.distance_formula, c.scale_self (by norm_num : (0:ℝ) ≤ 1/2),
    c.scale_right (by norm_num : (0:ℝ) ≤ 1/2),c.symm x (c.add x y),
    c.sum_left,c.sum_self,mul_pow,c.distance_formula x y]
  ring

include c in
theorem midpoint (x y : P) : ∃ m, dist x m = 1/2 * dist x y ∧ dist y m = 1/2 * dist x y :=
  ⟨_,c.midpoint_left x y,by rw [c.comm x y,dist_comm x y];exact c.midpoint_left y x⟩

end Cone

namespace Rank
variable {L : Type*} [Lattice L] [BoundedOrder L] (h : Rank L)

/-- This predicate permits any choice of apex, any sum and any dilations.
The metric alone is fixed. -/
def HasCone : Prop := Nonempty (@Cone (Flag L) h.metric)

theorem exact_of_cone (hc : h.HasCone) : ∀ x y, h.ModularPair x y := by
  letI := h.metric
  obtain ⟨c⟩ := hc
  apply h.exact_of_midpoints
  exact fun A B => c.midpoint A B

theorem pairing_empty (A : Flag L) : h.pairing (Flag.single ⊥) A = 0 := by
  rw [h.pairing_rows]
  have hz : (fun a => ∫ b, h.overlap (Flag.single (⊥ : L) a) (A b) ∂Quadrant.ray)
      =ᵐ[Quadrant.ray] 0 := by
    filter_upwards [MeasureTheory.ae_restrict_mem
      (μ := MeasureTheory.volume) (measurableSet_Ioi (a := (0:ℝ)))] with a ha
    simp [Flag.single_pos _ (show 0 < a from ha)]
  rw [MeasureTheory.integral_congr_ae hz]
  simp

theorem polar_eq (A B : Flag L) :
    @polar _ h.metric (Flag.single ⊥) A B = h.pairing A B := by
  change (h.distance A (Flag.single ⊥)^2 + h.distance B (Flag.single ⊥)^2 -
    h.distance A B^2)/2 = _
  simp only [h.distance_sq, square,h.pairing_comm A (Flag.single ⊥),
    h.pairing_comm B (Flag.single ⊥),h.pairing_empty]
  ring

theorem dist_empty_sq (A : Flag L) : h.distance A (Flag.single ⊥)^2 = h.pairing A A := by
  rw [h.distance_sq,square,h.pairing_comm A (Flag.single ⊥),h.pairing_empty,h.pairing_empty]
  ring

variable [Fintype L]

/-- The sum in this model is the lattice convolution. -/
def modularCone (hm : ∀ x y, h.ModularPair x y) : @Cone (Flag L) h.metric :=
  letI := h.metric
  {
  apex := Flag.single ⊥
  add := Flag.convolution
  scale r A := if hr : 0 < r then A.dilate r hr else Flag.single ⊥
  homogeneous r hr A B := by
    rw [h.polar_eq,h.polar_eq]
    rcases hr.eq_or_lt with rfl | hr
    · simp [h.pairing_empty]
    rw [dif_pos hr,h.pairing_dilate_left]
  superadditive A B C := by
    simp only [h.polar_eq]
    exact h.comparison_pairing (h.splits_convolution A B (fun _ _ _ _ => hm _ _)) C
  sum_bound A B := by
    change h.distance (A.convolution B) (Flag.single ⊥) ^ 2 ≤
      h.distance A (Flag.single ⊥) ^ 2 + h.distance B (Flag.single ⊥) ^ 2 +
      2 * @polar _ h.metric (Flag.single ⊥) A B
    simp only [h.dist_empty_sq,h.polar_eq]
    exact (h.split_norm (h.splits_convolution A B (fun _ _ _ _ => hm _ _))).le }

theorem cone_iff : h.HasCone ↔ ∀ x y, h.ModularPair x y :=
  ⟨h.exact_of_cone,fun hm => ⟨h.modularCone hm⟩⟩

end Rank

namespace Observation

/-- The full metric space of finite observation flags can itself be a cone
only on a sample with at most two positive atoms. -/
theorem cone_iff_card {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 < p a)
    (hn : ∑ a, p a = 1) :
    (shannon p hp hn).HasCone ↔ Fintype.card Ω ≤ 2 := by
  letI : Fintype (Observation Ω) := @Fintype.ofFinite _ finite
  rw [Rank.cone_iff, ← Rank.all_midpoints_iff,all_midpoints_iff_card]

end Observation
end Filtrations
