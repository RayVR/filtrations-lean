import Exchange
import Reconstruction
import Rescale

/-!
# The height inequality and its domain at every scale

The same iteration of shifted meets and joins works for each
divergent scale. If two points have finite height at one scale,
all their local excesses vanish at any scale larger than every
fixed multiple of it.
-/

noncomputable section

open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {x y : X} {a b : ℝ}

open RealFiltration ValuedModule Discrete

namespace Rate

variable {q p : ℕ → ℝ≥0} (hq : ∀ k, 0 < q k)
  (large : Tendsto q (hyperfilter ℕ) atTop)

variable (s : Finset (HeightOneSpectrum (𝓞 F))) (u : HeightOneSpectrum (𝓞 F) → X)

include large in
private theorem along_path (hx : At q x a) (hy : At q y b) (r : ℝ) (n : ℕ) :
    let p := balance x y r n
    let T := test hq s u
    ∃ c d, At q p.1 c ∧ At q p.2 d ∧ c+d-T p.1-T p.2 = a+b-T x-T y := by
  induction n with
  | zero => exact ⟨a,b,hx,hy,rfl⟩
  | succ n ih =>
    obtain ⟨c,d,hc,hd,eq⟩ := ih
    obtain ⟨e,f,he,hf,law⟩ := exchange hq large s u hc hd
    rw [balance]
    refine ⟨e,f,he.shift hq large _,hf.shift hq large _,?_⟩
    rw [sub_sub,test_shift]
    unfold submodularGap at law
    linarith

private theorem double (hx : At q x a) {C : ℝ} (le : 2*(a-test hq s u x) ≤ C) :
    At q (x ∔ x) (C+test hq s u (x ∔ x)) := by
  have dbl : x ∔ x = (2 : ℝ≥0) • x := by
    simpa only [one_smul, one_add_one_eq_two] using smul_coneAdd_smul 1 1 x
  rw [dbl,test_smul]
  apply (hx.smul 2).mono
  rw [NNReal.coe_two]
  linarith

include large in
private theorem sum_raw (hx : (x,a) ∈ witnesses X q) (hy : (y,b) ∈ witnesses X q) :
    let T := test hq s u
    At q (x ∔ y) (a+b-T x-T y+T (x ∔ y)) := by
  let T := test hq s u
  let C := a+b-T x-T y
  let U := {z : X | At q z (C+T z)}
  have cl : IsClosed U := (closed q X).preimage
    (continuous_id.prodMk (continuous_const.add (continuous_test hq s u)))
  obtain ⟨_,_,hw,_⟩ := id hx
  obtain ⟨_,_,hz,_⟩ := id hy
  obtain ⟨r,hr,h,h'⟩ := approximation_width hw hz
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (2*r)
  rw [mul_zero] at lim
  apply cl.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε pos => ?_
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const pos).exists
  let p := balance x y r n
  obtain ⟨c,d,hc,hd,eq⟩ := along_path hq large s u (of_mem hx) (of_mem hy) r n
  obtain ⟨sm,le,le'⟩ := balance_estimate hr h h' n
  have near : dist p.1 p.2 < ε :=
    (dist_bound (by positivity) le le').trans_lt (by rwa [← mul_assoc])
  by_cases small : 2 * (c - T p.1) ≤ C
  · refine ⟨p.1 ∔ p.1, double hq s u hc small, ?_⟩
    rw [← sm]
    exact (dist_coneAdd_coneAdd_le p.1 p.2 p.1 p.1).trans_lt
      (by simpa only [dist_self,zero_add,dist_comm p.2 p.1] using near)
  have small' : 2 * (d - T p.2) ≤ C := by
    change c+d-T p.1-T p.2 = C at eq
    linarith
  refine ⟨p.2 ∔ p.2,double hq s u hd small',?_⟩
  rw [← sm]
  exact (dist_coneAdd_coneAdd_le p.1 p.2 p.2 p.2).trans_lt (by simpa using near)

include large in
/-- The height of a sum plus its local gain is at most the sum of
the two height bounds. The local directions may differ by prime. -/
theorem sum (hx : At q x a) (hy : At q y b) :
    let T := test hq s u
    At q (x ∔ y) (a+b-T x-T y+T (x ∔ y)) := by
  let T := test hq s u
  let f (z : (X × ℝ) × (X × ℝ)) :=
    (z.1.1 ∔ z.2.1, z.1.2 + z.2.2 - T z.1.1 - T z.2.1 + T (z.1.1 ∔ z.2.1))
  have ht : Continuous T := continuous_test hq s u
  have hf : Continuous f := by unfold f; fun_prop
  exact extend_two (P := fun z => At q (f z).1 (f z).2) hx hy
    ((closed q X).preimage hf) fun _ _ _ _ hw hz => sum_raw hq large s u hw hz


include large in
/-- The local pairing and the global height use the same rate q.
Each prime may have its own real depth. -/
theorem contact_budget (r : HeightOneSpectrum (𝓞 F) → ℝ≥0) (hy : At q y b) (hx : At q x a) :
    ∑ v ∈ s, v.normalizedLogNorm * ((X.lattices v).pairing.atScales hq).excess y (r v • x) ≤
      b + ‖y‖ * Real.sqrt (2 * weight s r * a) := by
  refine contact_by_gain _ s r (nonneg hq large hx) fun t => ?_
  exact nonneg hq large (sum hq large s (fun v => r v • x) (hy.smul t) hx)

include large in
/-- If the reference has height zero, all primes and all depths
share the single bound on the other point. -/
theorem contact_total (hy : At q y b) (hx : At q x 0) :
    let E := fun (v : HeightOneSpectrum (𝓞 F)) (r : ℝ≥0) =>
      v.normalizedLogNorm * ((X.lattices v).pairing.atScales hq).excess y (r • x)
    (∀ v, BddAbove (Set.range (E v))) ∧
      Summable (fun v => ⨆ d, E v d) ∧ (∑' v, ⨆ d, E v d) ≤ b := by
  intro E
  apply independent_tests (fun v => by
    simp [E,BusemannPairing.excess,BusemannPairing.zero_right])
  intro s r
  simpa only [E,mul_zero,add_zero,Real.sqrt_zero] using contact_budget hq large s r hy hx

include large in
theorem no_contact (hy : At q y 0) (hx : At q x 0) (v : HeightOneSpectrum (𝓞 F)) :
    ((X.lattices v).pairing.atScales hq).excess y x = 0 := by
  have le : v.normalizedLogNorm * ((X.lattices v).pairing.atScales hq).excess y x ≤ 0 := by
    simpa using contact_budget hq large {v} (fun _ => 1) hy hx
  have lo := ((X.lattices v).pairing.atScales hq).inner_le y x
  exact le_antisymm (nonpos_of_mul_nonpos_right le v.normalizedLogNorm_pos) (sub_nonneg.mpr lo)

include hq in
/-- Passing to a scale above all fixed multiples sends any finite
height bound to zero. -/
theorem faster (hp : ∀ k, 0 < p k)
    (big : ∀ r : ℝ≥0, ∀ᶠ k in hyperfilter ℕ, q k * r ≤ p k) (hx : At q x a) :
    At p x 0 := by
  have ratio : Tendsto (fun k => (q k : ℝ) / p k) (hyperfilter ℕ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [big (⟨ε/2,by positivity⟩ : ℝ≥0)⁻¹] with k hk
    have he : (0:ℝ) < ε/2 := by positivity
    have le : (q k : ℝ) * (ε/2)⁻¹ ≤ p k := by exact_mod_cast hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (NNReal.coe_pos.mpr (hp k))]
    rw [← div_eq_mul_inv,div_le_iff₀ he] at le
    exact le.trans_lt (by rw [mul_comm ε]; gcongr; exact NNReal.coe_pos.mpr (hp k); linarith)
  simpa using change hq hp ratio hx

/-- The entire closed domain becomes a zero set at a faster scale. -/
theorem faster_closed (hq : ∀ k, 0 < q k) (hp : ∀ k, 0 < p k)
    (big : ∀ r : ℝ≥0, ∀ᶠ k in hyperfilter ℕ, q k * r ≤ p k) :
    closure {z : X | ∃ c, At q z c} ⊆ {z : X | At p z 0} := by
  refine closure_minimal ?_ ((closed p X).preimage (continuous_id.prodMk continuous_const))
  rintro z ⟨c,hc⟩
  exact faster hq hp big hc

include large in
/-- No contact persists at infinity on the closed domain of finite height. -/
theorem no_residual (hy : y ∈ closure {z : X | ∃ c, At q z c})
    (hx : x ∈ closure {z : X | ∃ c, At q z c}) (v : HeightOneSpectrum (𝓞 F)) :
    Depth.residual (profile ((X.lattices v).pairing.atScales hq) y x) = 0 := by
  obtain ⟨p,hp,big,eq⟩ := (largest_faster v y x hq).1
  have lp : Tendsto p (hyperfilter ℕ) atTop :=
    tendsto_atTop_mono' _ (by simpa only [EventuallyLE,mul_one] using big 1) large
  have sub := faster_closed (X := X) hq hp big
  exact eq.symm.trans (no_contact hp lp (sub hy) (sub hx) v)

open scoped fwdDiff

/-- Every scale has a strictly smaller scale. The closed domain of
the latter is a proper subset of the zero set of the former. -/
theorem smaller (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F))
    (hp : ∀ k, 0 < p k) (lp : Tendsto p (hyperfilter ℕ) atTop) :
    ∃ q : ℕ → ℝ≥0, (∀ k, 0 < q k) ∧ Tendsto q (hyperfilter ℕ) atTop ∧
      (∀ r : ℝ≥0, ∀ᶠ k in hyperfilter ℕ, q k * r ≤ p k) ∧
      closure {z : X | ∃ c, At q z c} ⊂ {z : X | At p z 0} := by
  obtain ⟨y,z,q,hq,hy,hz,_,_,_,lq,big,m⟩ := slow_contact X v lp
  refine ⟨q,hq,lq,big,faster_closed hq hp big,fun back => ?_⟩
  let f := profile ((X.lattices v).pairing.atScales hq) y z
  have slope (n : ℕ) : Δ_[1] f n = Real.log v.p := by
    simp only [f,fwdDiff,m]
    push_cast
    ring
  have eq : Depth.residual f = Real.log v.p := by simp [Depth.residual,slope]
  have null : Depth.residual f = 0 := no_residual hq lq (back hy) (back hz) v
  exact (Real.log_pos (by exact_mod_cast v.prime_p.one_lt : (1 : ℝ) < v.p)).ne' (eq.symm.trans null)

/-- All points of a separable family admit a common zero-height
scale if their truncations converge. The scale can exceed any given
lower bound, and every larger scale has the same property. -/
theorem common_zero {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z]
    [Nonempty Z] (f : Z → X) (hf : Continuous f)
    (ht : ∀ z, Tendsto (fun R : ℕ => (f z).truncate R) atTop (𝓝 (f z)))
    (b : ℕ → ℝ≥0) :
    ∃ q : ℕ → ℝ≥0, (∀ k, 0 < q k) ∧ Tendsto q (hyperfilter ℕ) atTop ∧
      (∀ k, b k ≤ q k) ∧ ∀ p : ℕ → ℝ≥0, (∀ᶠ k in hyperfilter ℕ, q k ≤ p k) →
        ∀ z, At p (f z) 0 := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq Z
  let ε (k : ℕ) := 1 / ((k : ℝ) + 1)
  have pick (k : ℕ) : ∃ t : ℝ≥0, k < t ∧ b k ≤ t ∧
      ∀ u ≥ t, ∀ i ≤ k, ∀ R ≤ k, cheap X ((f (d i)).out k) R u (ε k) := by
    have all : ∀ᶠ u : ℝ≥0 in atTop,
        ∀ i ≤ k, ∀ R ≤ k, cheap X ((f (d i)).out k) R u (ε k) :=
      (Set.finite_Iic k).eventually_all.mpr fun i _ =>
        (Set.finite_Iic k).eventually_all.mpr fun R _ =>
          eventually_cheap X _ R Nat.one_div_pos_of_nat
    obtain ⟨m,hm⟩ := eventually_atTop.mp all
    obtain ⟨t,high,high',ht⟩ := ((eventually_gt_atTop (k : ℝ≥0)).and
      ((eventually_ge_atTop (b k)).and (eventually_ge_atTop m))).exists
    exact ⟨t,high,high',fun u hu => hm u (ht.trans hu)⟩
  choose q high bd ok using pick
  have lim : Tendsto q (hyperfilter ℕ) atTop :=
    tendsto_atTop_mono (fun k => (high k).le)
      (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  have null : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  refine ⟨q,fun k => zero_le.trans_lt (high k),lim,bd,fun p hp z => ?_⟩
  have zero : IsClosed {z : X | At p z 0} :=
    (closed p X).preimage (continuous_id.prodMk continuous_const)
  refine hd.induction_on (p := fun z => At p (f z) 0) z (zero.preimage hf) fun i => ?_
  refine zero.mem_of_tendsto (ht (d i)) (Eventually.of_forall fun R => ?_)
  refine zero_of_cheap (f (d i)).represents_out R null ?_
  filter_upwards [hp,Nat.hyperfilter_le_atTop (eventually_ge_atTop i),
    Nat.hyperfilter_le_atTop (eventually_ge_atTop R)] with k hk hi hr
  exact ok k _ hk i hi R hr

/-- Exact description of the union of the closed finite-height domains.
In fact one can arrange height zero. -/
theorem domains (x : X) :
    (∃ q : ℕ → ℝ≥0, (∀ k, 0 < q k) ∧ Tendsto q (hyperfilter ℕ) atTop ∧
      x ∈ closure {z : X | ∃ c, At q z c}) ↔
      Tendsto (fun R : ℕ => x.truncate R) atTop (𝓝 x) := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact truncate_limit h
  intro h
  obtain ⟨q,hq,large,_,zero⟩ := common_zero (fun _ : Unit => x) continuous_const (fun _ => h) 0
  exact ⟨q,hq,large,subset_closure ⟨0,zero q (.of_forall fun _ => le_rfl) ()⟩⟩

end Rate

end HeightGeometry
