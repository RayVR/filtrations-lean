import LocalMixture

/-!
# Counts before the limit of the step lattices

Modulo a ball of depth n every image has length between
zero and n times the row count. This bound is uniform in
the scale and in all labels, even in different frames.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House

namespace HeightGeometry.Scales
variable {O : Type} [CommRing O] {I J : Type} [Fintype I] [Fintype J]
  (J₀ : ConvexLogVolume O) (p : Matrix I J O) (s : J → Label)
  {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
local notation "V" => ((Site →₀ ℝ) × ℝ)


open Gaussian.ConvexLogVolume PlaceModule MetricLattice ValuedLattice
variable (n : ℕ)
local notation "M₀" => (averageConvex J₀ small avg)
local notation "at₀(" H "," t ")" =>
  (PlaceModule.ball (ConvexLogVolume.placeModule H) t)
local notation "conv(" H "," s "," c ")" =>
  (at₀(H,0) J ⊓ Sub.box (ConvexLogVolume.lattice H ∘ (c • s)))
local notation "levels(" H "," s ")" =>
  (Sub.box (fun j => ConvexLogVolume.step H (s j)))
local notation "dim₀(" H "," p "," s "," c ")" =>
  (Sub.conditions conv(H,s,c) p (at₀(H,(n:ℤ)) I))
local notation "dim₁(" H "," p "," s ")" =>
  (Sub.conditions (Subtype.val levels(H,s) n) p (at₀(H,(n:ℤ)) I))

local notation "cap₀(" I "," n ")" => (fun _ : I => ((0,-(n:ℝ)) : Label))
local notation "post(" H "," p "," s ")" =>
  (LogVolume.vol (ConvexLogVolume.toLogVolume H) (Matrix.bordered p) (Sum.elim 0 s) -
    ∑ j, Prod.snd (s j))
variable (c : ℝ≥0)

theorem before_bound :
    ‖dim₀(J₀,p,s,c)‖ ≤ n * (Fintype.card I:ℝ) := by
  have ok : p ∈ (conv(J₀,s,c)).hom (at₀(J₀,0) I) := by
    apply Sub.hom_mono inf_le_left le_rfl
    rw [ball_eq_box (ι := J),ball_eq_box (ι := I)]
    exact Sub.mem_pow_hom_pow _ _
  have h : (conv(J₀,s,c)).mapSup p (at₀(J₀,(n:ℤ)) I) ≤ at₀(J₀,0) I :=
    Sub.mapSup_le_iff.mpr ⟨ok,ball_antitone (by simp)⟩
  have k := val_mono h
  rw [val_ball,Int.cast_zero,zero_mul,neg_zero] at k
  have lo : 0 ≤ dim₀(J₀,p,s,c) :=
    sub_nonneg.mpr (val_mono (Sub.mapSup_le_iff.mp le_rfl).2)
  rw [Real.norm_eq_abs,abs_of_nonneg lo,Sub.conditions,val_ball,Int.cast_natCast]
  linarith only [k]

theorem before_path : Continuous (fun v => dim₀(J₀,p,(path s v),c)) := by
  classical
  have a := post_continuous J₀ (Matrix.fromRows 1 p) (Sum.elim (c • s) cap₀(I,n))
  have b := post_continuous J₀ (1 : Matrix J J O) (c • s)
  have e := a.sub b
  simp_rw [path_sum,path_cap,path_dilate] at e
  simp_rw [at_cut]
  exact e

include small avg in
theorem before_averaged :
    dim₀(M₀,p,s,c) = ∫ v, dim₀(J₀,p,(path s v),c) ∂ρ := by
  classical
  rw [at_cut,post_avg,post_avg]
  rw [← integral_sub (bounded_integral small (post_continuous _ _ _))
    (bounded_integral small (post_continuous _ _ _))]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [at_cut,path_sum,path_cap,path_dilate]

theorem count_limit :
    Tendsto (fun k : ℕ => dim₀(J₀,p,s,(k:ℝ≥0))) atTop (𝓝 dim₁(J₀,p,s)) :=
  (J₀.tendsto_conditions p s (n := n) le_rfl).comp tendsto_natCast_atTop_atTop

end HeightGeometry.Scales
