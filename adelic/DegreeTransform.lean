import DegreeTilt

/-!
# The same quadratic transform at both boundaries

For fixed x, the loss of squared norm divided by 2t is the
minimum cost with a squared distance penalty. Its supremum
as t decreases to zero recovers the entire closed epigraph.

All values of the transform use only the independent rank tests.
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
  {x y : Ultrapower (RealFiltration L)} {a t : ℝ}

namespace Degree

variable {C : ℝ} (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
  (meet : ∀ A ∈ D, ∀ B ∈ D, A ⊓ B ∈ D)
  (join : ∀ A ∈ D, ∀ B ∈ D, A ⊔ B ∈ D) (law : Exchange D g)
  (zero : ∀ k, g k ⊥ = 0)
  (bound : ∀ p : Ultrapower (RealFiltration L), ∀ c : ℝ,
    (p,c) ∈ closure (witnesses D g) → -c ≤ C*‖p‖)

include top bot meet join law zero bound in
theorem proximal (x : V) (ht : 0 < t) :
    ∃ p : V, ∃ c : ℝ, (p,c) ∈ closure (witnesses D g) ∧
      RankResponse D (tilt g x t) p ∧
      ‖x‖^2 - rankValue D (tilt g x t) = dist p x ^ 2 + 2*t*c ∧
      ∀ y : V, ∀ b : ℝ, (y,b) ∈ closure (witnesses D g) →
        dist p y ^ 2 + (dist p x ^ 2 + 2*t*c) ≤ dist y x ^ 2 + 2*t*b := by
  have up (q : V) (a : ℝ) (mem : (q,a) ∈ closure (witnesses D (tilt g x t))) :
      -a ≤ (‖x‖+t*C)*‖q‖ := by
    have le := bound _ _ ((tilt_epigraph ht).mp mem)
    rw [← neg_div,div_le_iff₀ ht] at le
    linarith only [le,inner_le_norm_mul_norm q x]
  have vanish (k : ℕ) : tilt g x t k ⊥ = 0 := by simp [tilt,zero,inner_indicator_bot]
  obtain ⟨q,hq,hit,all,sharp⟩ := gradient_of_linear top bot meet join
    (law.tilt x ht) vanish up
  let c := (-‖q‖^2+⟪q,x⟫)/t
  have eq : c*t = -‖q‖^2+⟪q,x⟫ := div_mul_cancel₀ _ ht.ne'
  have val := rank_response ⟨⊤,top⟩ hq vanish sharp
  refine ⟨q,c,(tilt_epigraph ht).mp hit,val,?_,fun y b hy => ?_⟩
  · rw [← val.1,dist_sq_eq]
    linarith only [eq]
  have mem : (y,t*b-⟪y,x⟫) ∈ closure (witnesses D (tilt g x t)) := by
    rw [tilt_epigraph ht,sub_add_cancel,mul_div_cancel_left₀ _ ht.ne']
    exact hy
  rw [dist_sq_eq,dist_sq_eq,dist_sq_eq]
  linarith only [all _ _ mem,eq]

include top bot meet join law zero bound in
theorem transform_bound (x : V) (ht : 0 < t) (b : ℝ) :
    b ≤ (‖x‖^2 - rankValue D (tilt g x t))/(2*t) ↔
      ∀ y : V, ∀ a : ℝ, (y,a) ∈ closure (witnesses D g) → b ≤ a + dist y x^2/(2*t) := by
  obtain ⟨p,c,mem,_,eq,least⟩ := proximal top bot meet join law zero bound x ht
  simp only [eq,le_div_iff₀ (by positivity : 0 < 2*t)]
  constructor
  · intro h y a ha
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [h,least y a ha,sq_nonneg (dist p y)]
  intro h
  have le := h p c mem
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at le
  linarith only [le]

include top bot meet join law zero bound in
theorem epigraph_from_ranks (x : V) (b : ℝ) :
    (x,b) ∈ closure (witnesses D g) ↔ ∀ t : ℝ, 0 < t →
      ‖x‖^2 - rankValue D (tilt g x t) ≤ 2*t*b := by
  constructor
  · intro h t ht
    obtain ⟨p,c,_,_,eq,least⟩ := proximal top bot meet join law zero bound x ht
    have le := least x b h
    rw [dist_self] at le
    linarith only [le,eq,sq_nonneg (dist p x)]
  intro cap
  apply closure_closure (s := witnesses D g) ▸
    (show (x,b) ∈ closure (closure (witnesses D g)) from ?_)
  apply Metric.mem_closure_iff.mpr
  intro ε pos
  let f (s : ℝ) := 4*s*(b + |C| * ‖x‖) + (2*s*|C|)^2
  have cont : Continuous f := by unfold f; fun_prop
  have lim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  obtain ⟨s,hs,small⟩ := (eventually_mem_nhdsWithin.and
    (lim.eventually_lt_const (sq_pos_of_pos pos))).exists
  change 0 < s at hs
  obtain ⟨p,c,mem,_,eq,_⟩ := proximal top bot meet join law zero bound x hs
  have le := cap s hs
  rw [eq] at le
  have cheap : c ≤ b := le_of_mul_le_mul_left
    ((le_add_of_nonneg_left (sq_nonneg _)).trans le) (by positivity : 0 < 2*s)
  have norm : ‖p‖ ≤ dist p x + ‖x‖ := by
    simpa only [CatZeroCone.norm_def] using dist_triangle p x 0
  have cost := (bound p c mem).trans
    (mul_le_mul (le_abs_self C) norm (CatZeroCone.norm_nonneg p) (abs_nonneg C))
  have close : dist p x ^ 2 < ε^2 := by
    unfold f at small
    linarith only [le,mul_le_mul_of_nonneg_left cost hs.le,
      sq_nonneg (dist p x - 2*s*|C|),small]
  have near : dist x p < ε := by rw [dist_comm]; exact lt_of_pow_lt_pow_left₀ 2 pos.le close
  exact ⟨_,raise mem cheap,by simp [Prod.dist_eq,near]⟩

end Degree
end HeightGeometry
