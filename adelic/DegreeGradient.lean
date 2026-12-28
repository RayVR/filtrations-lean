import DegreeBalance
import EpigraphMinimum

/-!
# A filtration from exchange alone

Finite quadratic bounds on flags and asymptotic supermodularity
give existence and sharpness. No maximum at a finite stage is
assumed. The mean is forced by translations in both directions.
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit Filter Topology RealFiltration
  MetricLattice Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "U" => (hyperfilter ℕ)
local notation "V" => Ultrapower (RealFiltration L)

variable {D : Set L} {g : ℕ → L → ℝ} {b : ℝ}
  {p : Ultrapower (RealFiltration L)}
  {x y : RealFiltration L} {R : ℝ} {w v : ℕ → RealFiltration L}

namespace Degree

variable (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
  (meet : ∀ A ∈ D, ∀ B ∈ D, A ⊓ B ∈ D)
  (join : ∀ A ∈ D, ∀ B ∈ D, A ⊔ B ∈ D) (law : Exchange D g)

private theorem scale_closure {Y : Type*} [CatZeroCone Y] {S : Set (Y × ℝ)}
    (s : ℝ≥0) (scale : ∀ u : Y, ∀ c : ℝ, (u,c) ∈ S → (s • u,s*c) ∈ S)
    {x : Y} {a : ℝ} (h : (x,a) ∈ closure S) : (s • x,s*a) ∈ closure S := by
  have cf : Continuous (fun z : Y × ℝ => (s • z.1,(s:ℝ)*z.2)) := by fun_prop
  have sub : Set.MapsTo (fun z : Y × ℝ => (s • z.1,(s:ℝ)*z.2)) S S :=
    fun z => scale z.1 z.2
  exact sub.closure cf h

include top bot in
theorem closed_scale {a : ℝ} (s : ℝ≥0) (h : (p,a) ∈ closure (witnesses D g)) :
    (s • p,s*a) ∈ closure (witnesses D g) :=
  scale_closure s (fun _ _ hx => scale_mem top bot hx s) h

include top bot meet join law in
theorem closed_sum {q : V} {a : ℝ} (h : (p,a) ∈ closure (witnesses D g))
    (k : (q,b) ∈ closure (witnesses D g)) :
    (p ∔ q,a+b) ∈ closure (witnesses D g) := by
  let f : (V × ℝ) × (V × ℝ) → V × ℝ := fun z => (z.1.1 ∔ z.2.1,z.1.2+z.2.2)
  have cl : IsClosed (f ⁻¹' closure (witnesses D g)) :=
    isClosed_closure.preimage (by unfold f; fun_prop)
  have pair : ((p,a),(q,b)) ∈ closure (witnesses D g ×ˢ witnesses D g) := by
    rw [closure_prod_eq]
    exact ⟨h,k⟩
  refine closure_minimal (s := witnesses D g ×ˢ witnesses D g) ?_ cl pair
  exact fun _ hz => add_pair meet join law top bot hz.1 hz.2

include top bot in
theorem closed_estimate (cap : FlagBound D g b) {a : ℝ}
    (h : (p,a) ∈ closure (witnesses D g)) : 2*(-a) - ‖p‖^2 ≤ b := by
  have cl : IsClosed {z : V × ℝ | 2*(-z.2) - ‖z.1‖^2 ≤ b} :=
    isClosed_le (by fun_prop) continuous_const
  exact closure_minimal (fun _ hz => flag_estimate top bot cap hz) cl h

include top bot in
theorem raw_support (zero : ∀ k, g k ⊥ = 0)
    (all : ∀ (q : V) (b : ℝ), (q,b) ∈ witnesses D g → -b ≤ ⟪p,q⟫) :
    p ∈ degreeSupport D g := by
  have shift (t b : ℝ) (le : ∀ᶠ k in U, b ≤ t * g k ⊤) : b ≤ t * p.mean := by
    have inside : ((0:V).shift t,-b) ∈ witnesses D g := by
      have hz := Test.zero top bot
      refine ⟨_,Represents.zero.shift t,hz.shift t,fun ε pos => ?_⟩
      filter_upwards [le] with k hk
      rw [lovasz_shift _ ((hz.finite k).integrable_sub _),lovasz_zero,zero]
      linarith only [hk,pos]
    simpa only [neg_neg,Ultralimit.inner_shift,CatZeroCone.inner_zero_right,zero_add] using all _ _ inside
  rw [degreeSupport_iff (show D.Nonempty from ⟨⊤,top⟩)]
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro c lt
      by_contra bad
      have low : ∀ᶠ k in U, -c ≤ -1 * g k ⊤ := by
        filter_upwards [Ultrafilter.eventually_not.mpr bad] with k h
        linarith only [h]
      linarith only [lt,shift _ _ low]
    intro c gt
    by_contra bad
    have high : ∀ᶠ k in U, c ≤ 1 * g k ⊤ := by
      filter_upwards [Ultrafilter.eventually_not.mpr bad] with k h
      linarith only [h]
    linarith only [gt,shift _ _ high]
  intro S ok c le
  rw [CatZeroCone.inner_comm,← neg_neg c]
  refine all _ _ ⟨_,Layers.rep_indicator S,.indicators top bot ok,fun ε pos => ?_⟩
  filter_upwards [le] with k hk
  rw [lovasz_indicator,zero]
  linarith only [hk,pos]

include top bot meet join law in
theorem gradient_of_linear (zero : ∀ k, g k ⊥ = 0) {C : ℝ}
    (bound : ∀ q : V, ∀ c : ℝ, (q,c) ∈ closure (witnesses D g) → -c ≤ C*‖q‖) :
    ∃ p ∈ degreeSupport D g, (p,-‖p‖^2) ∈ closure (witnesses D g) ∧
      (∀ q : V, ∀ c : ℝ, (q,c) ∈ closure (witnesses D g) → -c ≤ ⟪p,q⟫) ∧
      ∀ a : ℝ, FlagBound D g a → ‖p‖^2 ≤ a := by
  let E : V → ℝ → Prop := fun q c => (q,c) ∈ closure (witnesses D g)
  have orig : E 0 0 := subset_closure (zero_mem top bot)
  obtain ⟨p,hit,all⟩ := epigraph_gradient E isClosed_closure orig
    (fun _ _ s h => closed_scale top bot s h)
    (fun _ _ _ _ => closed_sum top bot meet join law) bound
  exact ⟨p,raw_support top bot zero (fun q c h => all q c (subset_closure h)),hit,all,
    fun _ test => by linarith only [closed_estimate top bot test hit]⟩

include top bot meet join law in
theorem gradient (zero : ∀ k, g k ⊥ = 0) (cap : FlagBound D g b) :
    ∃ p ∈ degreeSupport D g, (p,-‖p‖^2) ∈ closure (witnesses D g) ∧
      ∀ a : ℝ, FlagBound D g a → ‖p‖^2 ≤ a := by
  let E : V → ℝ → Prop := fun q c => (q,c) ∈ closure (witnesses D g)
  have orig : E 0 0 := subset_closure (zero_mem top bot)
  have pos : 0 ≤ b := by simpa using closed_estimate top bot cap orig
  have bound (q : V) (c : ℝ) (mem : E q c) : -c ≤ √b * ‖q‖ := by
    rw [mul_comm]
    apply Real.le_mul_of_forall_two_mul_le_sq_add_sq (CatZeroCone.norm_nonneg _) (by positivity)
    intro s
    have le := closed_estimate top bot cap (closed_scale top bot s mem)
    rw [CatZeroCone.norm_smul] at le
    rw [Real.sq_sqrt pos]
    linarith only [le]
  obtain ⟨p,mem,hit,_,sharp⟩ := gradient_of_linear top bot meet join law zero bound
  exact ⟨p,mem,hit,sharp⟩

include top bot meet join law in
theorem exists_response (zero : ∀ k, g k ⊥ = 0) (cap : FlagBound D g b) :
    ∃! p : V, RankResponse D g p := by
  obtain ⟨p,mem,_,sharp⟩ := gradient top bot meet join law zero cap
  have eq := rank_recovery top mem zero sharp
  exact ⟨p,(eq p).mp rfl,fun y => (eq y).mpr⟩

end Degree
end HeightGeometry
