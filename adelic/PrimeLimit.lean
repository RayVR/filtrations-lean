import PrimeError

/-!
# A single local pairing recovers the global inner product

The observation may vary through any rational points that
eventually avoid each finite set. Take the local depth, in
logarithmic units, large compared with the logarithmic size
of integral coordinates. The prime can remain fixed.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

open HeightGeometry
open scoped House

variable {J : Type*} {l : Filter J} {s : J → F} {H : J → ℝ≥0}
  {v : J → HeightOneSpectrum (𝓞 F)} {r : J → ℝ≥0}


variable (points : Tendsto (fun i => (s i : OnePoint F)) l cofinite)
  (size : ∀ᶠ i in l, 1 ≤ H i ∧ ∃ u w : 𝓞 F, (w : F) ≠ 0 ∧
    (w : F) * s i = (u : F) ∧ ‖u‖₊ ≤ H i ∧ ‖w‖₊ ≤ H i)

include size in
theorem log_bound_pos : ∀ᶠ i in l, 0 < (1 + Real.log (H i : ℝ)) := by
  filter_upwards [size] with i h
  exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by exact_mod_cast h.1))

include points size

private theorem height_along (ν : I ↪ OnePoint F) {z : I → A}
    (hz : ∀ j, ∃ d, HeightLE (z j) d) (c : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, HeightLE ((c • hnFiltration ν z).fibre (s i : OnePoint F)) (C * (1 + Real.log (H i : ℝ))) := by
  obtain ⟨C,nn,bd⟩ := height_pencil ν hz c
  refine ⟨C,nn,?_⟩
  filter_upwards [size,points.eventually (Set.finite_range ν).eventually_cofinite_notMem]
    with i h off
  obtain ⟨one,u,w,nw,eq,hu,hw⟩ := h
  exact bd _ u w _ off nw eq one hu hw

/-- The limit detects distance to the smaller cone for every
member of the larger one. The slope and point vary together. -/
theorem diagonal_height (mem : Ω ∈ hnClosure A) {k : J → ℝ≥0}
    (large : Tendsto (fun i => (k i : ℝ) / (1 + Real.log (H i : ℝ))) l atTop) :
    Tendsto (fun i => lipschitzHeight (k i) (Ω.fibre (s i : OnePoint F)) / k i) l
      (𝓝 (infDist Ω (heightClosure A))) := by
  have kp : ∀ᶠ i in l, 0 < (k i : ℝ) := by
    filter_upwards [log_bound_pos size,large.eventually (eventually_gt_atTop 0)] with i hm hp
    exact (div_pos_iff_of_pos_right hm).mp hp
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have low := (height_fibre_distance mem).comp points
    filter_upwards [kp,low.eventually_const_lt hb] with i pos near
    exact near.trans_le ((le_div_iff₀ pos).mpr (by
      rw [mul_comm]; exact envelope_floor ..))
  unfold heightClosure at hb
  rw [infDist_closure] at hb
  have ne : {a | ∃ (I : Type) (_ : Fintype I) (ν : I ↪ OnePoint F) (z : I → A) (c : ℝ≥0),
      (∀ i, ∃ d, HeightLE (z i) d) ∧ a = c • hnFiltration ν z}.Nonempty :=
    closure_nonempty_iff.mp (heightClosure_nonempty A)
  obtain ⟨p,⟨I,f,ν,z,c,hz,rfl⟩,near⟩ := (infDist_lt_iff ne).mp hb
  let a := c • hnFiltration ν z
  obtain ⟨C,_,bd⟩ := height_along points size ν hz c
  have small := (large.const_div_atTop C).eventually_lt_const (sub_pos.mpr near)
  filter_upwards [kp,bd,small] with i pos ht h
  rw [div_div_eq_mul_div,div_lt_iff₀ pos] at h
  have hi : lipschitzHeight (k i) (a.fibre (s i : OnePoint F)) ≤ C * (1 + Real.log (H i : ℝ)) := by simpa using ht (k i)
  have est := lipschitzHeight_le_add_dist (Λ := k i) (x := Ω.fibre (s i : OnePoint F))
    (y := a.fibre (s i : OnePoint F)) (T := 0)
  rw [div_lt_iff₀ pos]
  have d := mul_le_mul_of_nonneg_left (dist_fibre_le Ω a (s i : OnePoint F)) pos.le
  change C * (1 + Real.log (H i : ℝ)) < (b - dist Ω a) * (k i : ℝ) at h
  linarith only [h,hi,d,est]

variable (escape : Tendsto (fun i => (v i).normalizedLogNorm * r i / (1 + Real.log (H i : ℝ))) l atTop)

include escape

/-- The heights of the individual fibres need not be finite.
The conclusion also has no degree hypothesis. -/
theorem prime_limit (left : Ω ∈ heightClosure A) (right : Ψ ∈ heightClosure A) :
    Tendsto (fun i => (v i).pairing.pair (Ω.fibre (s i : OnePoint F)) (r i • Ψ.fibre (s i : OnePoint F)) / r i)
      l (𝓝 ⟪Ω,Ψ⟫) := by
  have mp := log_bound_pos size
  have pos := depth_positive mp escape
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · have inner := (closure_inner (by
      intro I _ ν z s off t le
      exact adelic_full_contact z off le) (heightClosure_subset A left)
        (heightClosure_subset A right)).comp points
    filter_upwards [pos,inner.eventually_const_lt hc] with i hr lt
    rw [lt_div_iff₀ hr,mul_comm]
    refine lt_of_lt_of_le ?_ ((v i).pairing.inner_le_pairing ..)
    rw [CatZeroCone.inner_smul_right]
    exact mul_lt_mul_of_pos_left lt hr
  let E (p : LimitBundleFiltration A × LimitBundleFiltration A) :=
    ‖Ψ‖ * dist Ω p.1 + ‖p.1‖ * dist Ψ p.2
  have cont : Continuous (fun p => ⟪p.1,p.2⟫ + E p) := by unfold E; fun_prop
  have small : ∀ᶠ p in 𝓝 (Ω,Ψ), ⟪p.1,p.2⟫ + E p < c :=
    (cont.tendsto _).eventually_lt_const (by simpa [E] using hc)
  have near := mem_closure_iff_frequently.mp
    (show (Ω,Ψ) ∈ closure (_ ×ˢ _) from
      closure_prod_eq.symm.subset (Set.mk_mem_prod left right))
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,lt⟩ := (near.and_eventually small).exists
  have am := heightClosure_subset A (subset_closure ha)
  have bm := heightClosure_subset A (subset_closure hb)
  obtain ⟨I,f,ν,z,k,hz,rfl⟩ := ha
  obtain ⟨K,g,μ,y,d,hy,rfl⟩ := hb
  let a := k • hnFiltration ν z
  let b := d • hnFiltration μ y
  obtain ⟨B,_,ba⟩ := height_along points size ν hz k
  obtain ⟨C,nn,bb⟩ := height_along points size μ hy d
  have lim := (prime_limit_of_bounds am bm points mp escape nn ba bb).add_const (E (a,b))
  filter_upwards [pos,lim.eventually_lt_const lt] with i hr hi
  refine lt_of_le_of_lt ?_ hi
  have bd := (le_abs_self _).trans ((v i).pairing.abs_pair_sub_le
    (Ω.fibre (s i : OnePoint F)) (a.fibre (s i : OnePoint F)) (r i • Ψ.fibre (s i : OnePoint F)) (r i • b.fibre (s i : OnePoint F)))
  rw [CatZeroCone.norm_smul,dist_smul_smul,one_mul,one_mul,norm_fibre,norm_fibre] at bd
  grw [dist_fibre_le,dist_fibre_le] at bd
  all_goals try exact CatZeroCone.norm_nonneg a
  all_goals try exact mul_nonneg hr.le (CatZeroCone.norm_nonneg Ψ)
  change _ ≤ (v i).pairing.pair (a.fibre (s i : OnePoint F)) (r i • b.fibre (s i : OnePoint F)) / r i + E (a,b)
  dsimp only [E]
  rw [div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
  linarith only [bd]

end JetGeometry
