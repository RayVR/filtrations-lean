import LocalMixture

/-!
# A count with constant inputs needs no extra identity rows

When all the profiles vanish, intersecting the input with the
unit ball only replaces each shift b by min(0,b).
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House
namespace HeightGeometry.Scales
open Gaussian.ConvexLogVolume PlaceModule MetricLattice ValuedLattice
variable {O : Type} [CommRing O] {I J : Type} [Fintype I] [Fintype J]
  (H : ConvexLogVolume O) (p : Matrix I J O) (s : J → Label) (t : I → Label)
local notation "box₀(" H "," s ")" => (Sub.box (ConvexLogVolume.lattice H ∘ s))
local notation "cap(" H "," s ")" => (PlaceModule.ball (ConvexLogVolume.placeModule H) 0 J ⊓ box₀(H,s))
local notation "cost(" H "," p "," s "," t ")" =>
  (Sub.conditions cap(H,s) p box₀(H,t))
local notation "post(" H "," p "," s ")" =>
  (LogVolume.vol (ConvexLogVolume.toLogVolume H) (Matrix.bordered p) (Sum.elim 0 s) -
    ∑ j, Prod.snd (s j))
local notation "both(" p ")" => (Matrix.fromRows 1 p)
local notation "scalar(" s ")" => (fun j : J => ((0,min (0:ℝ) (Prod.snd (s j))) : Label))

theorem box_meet (X Y : J → H.placeModule.Sub Unit) :
    (Sub.box X ⊓ Sub.box Y) = Sub.box (fun i => X i ⊓ Y i) := by
  simp only [Sub.ext_iff,Sub.mem_inf,Sub.mem_box,Sub.toSubmodule_inf,
    Submodule.mem_inf,forall_and,implies_true]

theorem constant_cap : cap(H,(path s 0)) = box₀(H,scalar(s)) := by
  rw [ball_eq_box,box_meet H]
  apply congrArg Sub.box
  funext j
  have e : path s 0 j = (0,(s j).2) := Prod.ext (by simp [path,changeScale]) rfl
  simp only [ball_eq_lattice,Int.cast_zero,neg_zero,Function.comp_apply,e]
  rcases le_total 0 (s j).2 with h|h
  · rw [min_eq_left h,inf_eq_left.mpr (H.lattice_mono 0 h)]
  rw [min_eq_right h,inf_eq_right.mpr (H.lattice_mono 0 h)]

variable [DecidableEq I] [DecidableEq J]

theorem priced_meet : cost(H,p,s,t) =
    post(H,both(p),(s ⊕ᵥ t)) - post(H,(1 : Matrix J J O),s) := by
  exact (conditions_inf_box H _ p s t).trans (congrArg₂ (· - ·)
    (conditions_ball _ _ _) (conditions_ball _ _ _))

omit [DecidableEq J] in
theorem priced_zero : cost(H,p,(path s 0),t) =
    H.vol p.bordered (scalar(s) ⊕ᵥ t) - ∑ i, (t i).2 := by
  rw [constant_cap,Sub.conditions,val_bordered,val_box]

variable {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
local notation "avg₀(" H ")" => (averageConvex H small avg)

theorem meet_continuous : Continuous (fun u => cost(H,p,(path s u),(path t u))) := by
  simp_rw [priced_meet,← path_sum]
  exact (post_continuous H _ _).sub (post_continuous H _ _)

include small avg in
theorem meet_average : cost(avg₀(H),p,s,t) = ∫ v, cost(H,p,(path s v),(path t v)) ∂ρ := by
  simp_rw [priced_meet,← path_sum]
  rw [post_avg,post_avg,integral_sub (bounded_integral small (post_continuous _ _ _))
    (bounded_integral small (post_continuous _ _ _))]

end HeightGeometry.Scales
