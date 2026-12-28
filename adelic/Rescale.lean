import Spectrum
import Balance

/-!
# What a change of scale does to height

A countable collection of local measurements can be made at
slower scales. For points approximable by their truncations the
new representatives all have height zero at the original scale.
This gives an obstruction to a common height law at all scales.
-/

noncomputable section

open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {x y : X} {a b : ℝ}

open RealFiltration ValuedModule Discrete

open MetricLattice

/-- The distance to a truncation depends only on the dimensions
of the steps. Reduction at any finite place preserves it. -/
theorem truncate_distance (v : HeightOneSpectrum (𝓞 F)) (x : X) (R : ℝ≥0) :
    dist (v.red x) ((v.red x).truncate R) = dist x (x.truncate R) := by
  let f := (X.reductionAt v).subspaceHom (ι := Unit)
  have unit (z : X.M.Filtration) :
      dist (z.map f) ((z.map f).truncate R) = dist z (z.truncate R) := by
    have tails (c) : tail (z.map f).step c = tail z.step c := by
      simp only [tail_eq, step_map, ← f.map_top', f.val_map]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      (by simp only [dist_truncate_sq_eq_integral, tails])
  have rep := v.represents_red x.represents_out
  exact tendsto_nhds_unique (rep.tendsto_dist (rep.truncate R))
    ((x.represents_out.tendsto_dist (x.represents_out.truncate R)).congr fun k =>
      (unit (x.out k)).symm)

/-- Truncations of a witness are eventually constant. -/
private theorem witness_stable {p : ℕ → ℝ≥0} (h : (x,a) ∈ Rate.witnesses X p) :
    ∀ᶠ R : ℕ in atTop, x.truncate R = x := by
  obtain ⟨N,w,hw,_⟩ := h
  filter_upwards [eventually_ge_atTop N] with R hR
  apply (hw.represents.truncate R).unique hw.represents
  intro k
  have bd : ((k.factorial : ℝ≥0)⁻¹ • w k).IsBounded (R : ℝ≥0) :=
    ((hw.hasIntegerJumps k).isBounded.smul _).mono (by simp [NeZero.ne,hR])
  rw [RealFiltration.truncate, inf_eq_left.mpr bd.2, sup_eq_left.mpr bd.1]

/-- Every point in the closed domain is a limit of its truncations. -/
theorem truncate_limit {p : ℕ → ℝ≥0} (hx : x ∈ closure {u : X | ∃ c, Rate.At p u c}) :
    Tendsto (fun R : ℕ => x.truncate R) atTop (𝓝 x) := by
  have dense : x ∈ closure (Prod.fst '' Rate.witnesses X p) := by
    refine closure_minimal ?_ isClosed_closure hx
    rintro z ⟨c,hc⟩
    exact image_closure_subset_closure_image continuous_fst
      ⟨(z,c),hc,rfl⟩
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  obtain ⟨z,⟨⟨u,c⟩,h,rfl⟩,near⟩ := Metric.mem_closure_iff.mp dense _ (half_pos pos)
  filter_upwards [witness_stable h] with R eq
  have e := Ultralimit.dist_truncate_le x u R
  rw [eq] at e
  change dist x u < _ at near
  exact (dist_triangle _ u _).trans_lt
    ((add_lt_add (e.trans_lt near) ((dist_comm u x).trans_lt near)).trans_eq (add_halves _))

/-- A fixed truncation can be approximated by a finite filtration
with definable steps. The height of the latter is a real number. -/
theorem approximate_truncation (X : FiltrationCone F) (w : X.M.Filtration)
    (R : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ z : X.M.Filtration, z.IsFinite ∧ z.IsBounded R ∧
      z.StepsIn {U | IsDefinableFrom X.steps U} ∧ dist (w.truncate R) z < ε := by
  let z : X := ofConst (hyperfilter ℕ) w
  have l : lipschitzHeight 1 z < ε := (at_zero (constant_zero X w) 1).trans_lt pos
  obtain ⟨u,c,mem,_,close⟩ := exists_mem_heightWitnesses_of_lt l
  rw [NNReal.coe_one,one_mul] at close
  have nonneg := nonneg_of_mem_heightWitnesses mem
  obtain ⟨M,f,h,_⟩ := mem
  have lt : dist (z.truncate R) (u.truncate R) < ε := by
    refine (Ultralimit.dist_truncate_le ..).trans_lt ?_
    linarith [dist_comm z u]
  have ch := h.truncate R
  obtain ⟨k,hk⟩ := ((((Represents.const (𝒰 := hyperfilter ℕ) w).truncate R).tendsto_dist
    ch.represents).eventually_lt_const lt).exists
  refine ⟨_,(ch.hasIntegerJumps k).isFinite.smul _,?_,(ch.stepsIn k).smul .top .bot _,hk⟩
  exact ((ch.hasIntegerJumps k).isBounded.smul _).mono (by simp [NeZero.ne])

/-- A definable approximation with cost at most ε at displacement q. -/
def cheap (X : FiltrationCone F) (w : X.M.Filtration)
    (R : ℕ) (q : ℝ≥0) (ε : ℝ) : Prop :=
  ∃ z : X.M.Filtration, z.IsFinite ∧ z.IsBounded R ∧
    z.StepsIn {U | IsDefinableFrom X.steps U} ∧
    dist (w.truncate R) z < ε ∧ X.height z / q ≤ ε

theorem eventually_cheap (X : FiltrationCone F) (w : X.M.Filtration)
    (R : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ q : ℝ≥0 in atTop, cheap X w R q ε := by
  obtain ⟨z,hz,bz,sz,near⟩ := approximate_truncation X w R pos
  have high : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [(high.const_div_atTop (X.height z)).eventually_le_const pos] with t ht
  exact ⟨z,hz,bz,sz,near,ht⟩

theorem zero_of_cheap {p : ℕ → X.M.Filtration} (hp : Represents p x)
    (R : ℕ) {e : ℕ → ℝ} (he : Tendsto e (hyperfilter ℕ) (𝓝 0))
    {q : ℕ → ℝ≥0} (cost : ∀ᶠ k in hyperfilter ℕ, cheap X (p k) R (q k) (e k)) :
    Rate.At q (x.truncate R) 0 := by
  classical
  have all (k : ℕ) : ∃ z : X.M.Filtration, z.IsFinite ∧ z.IsBounded R ∧
      z.StepsIn {U | IsDefinableFrom X.steps U} ∧
      (cheap X (p k) R (q k) (e k) →
        dist ((p k).truncate R) z < e k ∧ X.height z / q k ≤ e k) := by
    by_cases h : cheap X (p k) R (q k) (e k)
    · obtain ⟨z,hz,bz,sz,more⟩ := h
      exact ⟨z,hz,bz,sz,fun _ => more⟩
    exact ⟨0,HasIntegerJumps.zero.isFinite,(HasIntegerJumps.zero.mono (Nat.zero_le R)).isBounded,
      stepsIn_zero .top .bot,fun m => (h m).elim⟩
  choose f fin bd steps near using all
  let Y := fun k : ℕ => (k.factorial : ℝ≥0) • f k
  have rep : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • Y k) (x.truncate R) := by
    simpa [Y, NeZero.ne] using
      ((hp.truncate R).congr_dist (y := f) (cost.mono fun k hk => (near k hk).1.le) he)
  refine Rate.of_larger fun c pos => Rate.of_mem (Rate.of_real (r := R) rep
    (fun k => (fin k).smul _) (fun k => ((bd k).smul _).mono (by simp))
    (fun k => (steps k).smul .top .bot _) ?_)
  filter_upwards [cost,he.eventually_le_const pos] with k h h'
  rw [Rate.cost,show Y k = (k.factorial : ℝ≥0) • f k from rfl, X.height_smul,
    NNReal.coe_natCast,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  exact (near k h).2.trans h'

/-! ## A common change of indices -/

/-- Retain countably many real limits while forcing all the
specified truncations to have height zero. This lemma allows
an independent countable list of upper bounds on the new rates. -/
private theorem slow_indices {r : ℕ → ℝ≥0} (large : Tendsto r (hyperfilter ℕ) atTop)
    (X : FiltrationCone F) (z : ℕ → X)
    (p : ℕ → ℕ → ℝ≥0) {I : Type} [Countable I] [Nonempty I]
    (f : I → ℕ → ℝ) (c : I → ℝ)
    (hf : ∀ i, Tendsto (f i) (hyperfilter ℕ) (𝓝 (c i))) :
    ∃ d : ℕ → ℕ, Tendsto d (hyperfilter ℕ) atTop ∧
      (∀ i, Tendsto (fun k => f i (d k)) (hyperfilter ℕ) (𝓝 (c i))) ∧
      (∀ i, ∀ t : ℝ≥0, ∀ᶠ k in hyperfilter ℕ, p i (d k) * t ≤ r k) ∧
      (∀ i, ∀ u : X, Represents (fun k => (z i).out (d k)) u →
        ∀ R : ℕ, Rate.At r (u.truncate R) 0) := by
  obtain ⟨j,hj⟩ := (Set.countable_univ (α := I)).exists_eq_range Set.univ_nonempty
  let ε (n : ℕ) := 1 / ((n : ℝ)+1)
  have sel (n : ℕ) : ∃ a : ℕ, n ≤ a ∧ ∀ i ≤ n, dist (f (j i) a) (c (j i)) < ε n := by
    apply Eventually.exists (f := (hyperfilter ℕ : Filter ℕ))
    refine (show ∀ᶠ a in hyperfilter ℕ, n ≤ a from
      Nat.hyperfilter_le_atTop (eventually_ge_atTop n)).and ?_
    exact (Set.finite_Iic n).eventually_all.mpr fun i _ =>
      Metric.tendsto_nhds.mp (hf (j i)) (ε n) Nat.one_div_pos_of_nat
  choose a ha' ha using sel
  have possible (n : ℕ) : ∀ᶠ k in hyperfilter ℕ,
      ∀ i ≤ n, p i (a n) * n ≤ r k ∧
        ∀ R ≤ n, cheap X ((z i).out (a n)) R (r k) (ε n) := by
    refine (Set.finite_Iic n).eventually_all.mpr fun i _ => ?_
    refine (large.eventually (eventually_ge_atTop _)).and ?_
    exact (Set.finite_Iic n).eventually_all.mpr fun R _ =>
      large.eventually (eventually_cheap X _ R Nat.one_div_pos_of_nat)
  obtain ⟨m,hm,ok⟩ := choose_depth _ possible
  have null : Tendsto (fun k => ε (m k)) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun k => a (m k),tendsto_atTop_mono (fun k => ha' (m k)) hm,
    fun i => ?_,fun i r => ?_,fun i u hu R => ?_⟩
  · obtain ⟨t,rfl⟩ := (show i ∈ Set.range j by rw [← hj]; trivial)
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [hm.eventually (eventually_ge_atTop t),null.eventually_lt_const hδ] with k hk e
    exact (ha (m k) t hk).trans e
  · have high : Tendsto (fun k => (m k : ℝ≥0)) (hyperfilter ℕ) atTop :=
      tendsto_natCast_atTop_atTop.comp hm
    filter_upwards [ok,hm.eventually (eventually_ge_atTop i),
      high.eventually (eventually_ge_atTop r)] with k h hi hr
    exact (mul_le_mul' le_rfl hr).trans (h i hi).1
  apply zero_of_cheap hu R null
  filter_upwards [ok,hm.eventually (eventually_ge_atTop i),
    hm.eventually (eventually_ge_atTop R)] with k h hi hr
  exact (h i hi).2 _ hr


/-- A countable set of points and local tests admits a common change
of indices. The new points have the same Gram matrix and the same
truncation errors. Every truncated point has height zero. -/
theorem rescale {r : ℕ → ℝ≥0} (large : Tendsto r (hyperfilter ℕ) atTop)
    (X : FiltrationCone F) (z : ℕ → X)
    (v : ℕ → HeightOneSpectrum (𝓞 F)) (p : ℕ → ℕ → ℝ≥0) (hp : ∀ i k, 0 < p i k) :
    ∃ d : ℕ → ℕ, ∃ u : ℕ → X, Tendsto d (hyperfilter ℕ) atTop ∧
      (∀ i, ∀ t : ℝ≥0, ∀ᶠ k in hyperfilter ℕ, p i (d k) * t ≤ r k) ∧
      (∀ i j, ⟪u i,u j⟫ = ⟪z i,z j⟫) ∧
      (∀ i, ∀ R : ℕ, Rate.At r ((u i).truncate R) 0 ∧
        dist ((u i).truncate R) (u i) = dist ((z i).truncate R) (z i)) ∧
      (∀ i j l, (((X.lattices (v l)).pairing.atScales (fun k => hp l (d k))).pair (u i) (u j)) =
        ((X.lattices (v l)).pairing.atScales (hp l)).pair (z i) (z j)) := by
  let I := ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  let f : I → ℕ → ℝ
    | .inl i, k => ‖(z i).out k‖
    | .inr (.inl (i,j)), k => ⟪(z i).out k,(z j).out k⟫
    | .inr (.inr (.inl (i,R))), k => dist (((z i).out k).truncate R) ((z i).out k)
    | .inr (.inr (.inr (i,j,l))), k =>
      (X.lattices (v l)).pairing.pair ((z i).out k) (p l k • (z j).out k) / (p l k : ℝ)
  let c : I → ℝ
    | .inl i => ‖z i‖
    | .inr (.inl (i,j)) => ⟪z i,z j⟫
    | .inr (.inr (.inl (i,R))) => dist ((z i).truncate R) (z i)
    | .inr (.inr (.inr (i,j,l))) =>
      ((X.lattices (v l)).pairing.atScales (hp l)).pair (z i) (z j)
  have hf : ∀ i, Tendsto (f i) (hyperfilter ℕ) (𝓝 (c i)) := by
    rintro (i|⟨i,j⟩|⟨i,R⟩|⟨i,j,l⟩)
    · exact (z i).represents_out.tendsto_norm
    · exact (z i).represents_out.tendsto_inner (z j).represents_out
    · exact ((z i).represents_out.truncate R).tendsto_dist (z i).represents_out
    exact (X.lattices (v l)).pairing.tendsto_atScales (hp l) (z i).represents_out
      (z j).represents_out
  obtain ⟨d,hd,lim,big,h⟩ := slow_indices large X z p f c hf
  let u (i : ℕ) : X := ofFamily (hyperfilter ℕ) fun k => (z i).out (d k)
  have rep (i : ℕ) : Represents (fun k => (z i).out (d k)) (u i) :=
    ⟨(lim (.inl i)).isBoundedUnder_le,rfl⟩
  refine ⟨d,u,hd,big,fun i j => ?_,fun i R => ⟨h i _ (rep i) R,?_⟩,fun i j l => ?_⟩
  · exact tendsto_nhds_unique ((rep i).tendsto_inner (rep j)) (lim (.inr (.inl (i,j))))
  · exact tendsto_nhds_unique (((rep i).truncate R).tendsto_dist (rep i))
      (lim (.inr (.inr (.inl (i,R)))))
  exact tendsto_nhds_unique
    ((X.lattices (v l)).pairing.tendsto_atScales (fun k => hp l (d k)) (rep i) (rep j))
    (lim (.inr (.inr (.inr (i,j,l)))))


theorem transfer_zero {u w : X} {r : ℕ → ℝ≥0}
    (ht : ∀ R : ℕ, Rate.At r (u.truncate R) 0 ∧
      dist (u.truncate R) u = dist (w.truncate R) w)
    (hw : Tendsto (fun R : ℕ => w.truncate R) atTop (𝓝 w)) : Rate.At r u 0 := by
  have hu : Tendsto (fun R : ℕ => u.truncate R) atTop (𝓝 u) := by
    refine Metric.tendsto_nhds.mpr fun ε pos => ?_
    exact (Metric.tendsto_nhds.mp hw ε pos).mono fun R h => (ht R).2.trans_lt h
  have cl : IsClosed {z : X | Rate.At r z 0} :=
    (Rate.closed r X).preimage (continuous_id.prodMk continuous_const)
  exact cl.mem_of_tendsto hu (Eventually.of_forall fun n => (ht n).1)

/-- Truncation errors agree if the reductions agree. -/
private theorem transfer_tail {v : HeightOneSpectrum (𝓞 F)}
    (hx : HeightLE x 0) (same : v.pairing.SamePairing y x) :
    Tendsto (fun R : ℕ => y.truncate R) atTop (𝓝 y) := by
  have eq : v.red y = v.red x := by
    have low := v.pairing_le_inner_red y x
    rw [← same y,BusemannPairing.pair_self,one_mul] at low
    apply dist_eq_zero.mp
    have high : dist (v.red y) (v.red x) ^ 2 ≤ 0 := by
      rw [dist_sq_eq, v.norm_red, v.norm_red, ← same_norm same]
      linarith
    exact le_antisymm (le_of_sq_le_sq (by simpa using high) le_rfl) dist_nonneg
  have h := truncate_limit (p := fun k : ℕ => k.factorial) (x := x)
    (subset_closure ⟨0,(Rate.factorial ..).mpr hx⟩)
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [Metric.tendsto_nhds.mp h ε pos] with R small
  rw [dist_comm, ← truncate_distance v, eq, truncate_distance,dist_comm]
  exact small

/-- At any divergent scale, two orthogonal points of height zero have
maximal contact at a slower, divergent scale. -/
theorem slow_contact (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F))
    {r : ℕ → ℝ≥0} (large : Tendsto r (hyperfilter ℕ) atTop) :
    ∃ y z : X, ∃ q : ℕ → ℝ≥0, ∃ hq : ∀ k, 0 < q k,
      Rate.At r y 0 ∧ Rate.At r z 0 ∧ ‖y‖ ^ 2 = Real.log v.p ∧ ‖z‖ ^ 2 = Real.log v.p ∧
      ⟪y,z⟫ = 0 ∧ Tendsto q (hyperfilter ℕ) atTop ∧
      (∀ t : ℝ≥0, ∀ᶠ k in hyperfilter ℕ, q k * t ≤ r k) ∧
      (∀ n, profile ((X.lattices v).pairing.atScales hq) y z n = n * Real.log v.p) := by
  obtain ⟨x,y,z,hx,_,_,ny,nz,ort,_,py,pz⟩ := two_periods X v
  let a (i : ℕ) := if i = 0 then y else z
  let p (i k : ℕ) := (k.factorial : ℝ≥0) * ((i+1 : ℕ) : ℝ≥0)
  have hp (i k) : 0 < p i k := mul_pos (NNReal.factorial_pos k) (by positivity)
  obtain ⟨d,u,hd,big,gram,ht,test⟩ := rescale large X a (fun _ => v) p hp
  let q (k : ℕ) := ((d k).factorial : ℝ≥0)
  have hq (k) : 0 < q k := NNReal.factorial_pos _
  have hy : Rate.At r (u 0) 0 := transfer_zero (ht 0)
    (transfer_tail hx (v := v) (by simpa [a] using py 1))
  have hz : Rate.At r (u 1) 0 := transfer_zero (ht 1)
    (transfer_tail hx (v := v) (by simpa [a] using pz 1))
  refine ⟨u 0,u 1,q,hq,hy,hz,?_,?_,?_,?_,?_,?_⟩
  · rw [← CatZeroCone.inner_self,gram,CatZeroCone.inner_self]
    exact ny
  · rw [← CatZeroCone.inner_self,gram,CatZeroCone.inner_self]
    exact nz
  · rw [gram]
    exact ort
  · exact tendsto_atTop_mono (f := fun k => (d k : ℝ≥0))
      (fun k => Nat.cast_le.mpr (Nat.self_le_factorial _)) (tendsto_natCast_atTop_atTop.comp hd)
  · intro r
    simpa [q,p] using big 0 r
  intro n
  cases n with
  | zero => simp [profile_zero]
  | succ n =>
    have hn : 0 < ((n+1 : ℕ) : ℝ≥0) := by positivity
    have ht' : ((X.lattices v).pairing.atScales (fun k => mul_pos (hq k) hn)).pair (u 0) (u 1) =
        ((X.lattices v).pairing.atScales (fun k => mul_pos (NNReal.factorial_pos k) hn)).pair y z :=
      test 0 1 n
    have e := fixed_factor v y z NNReal.factorial_pos hn
    change v.pairing.pair y _ = _ at e
    rw [pz _ y, ← py _ y, self_ray, ny] at e
    rw [profile,BusemannPairing.excess,one_mul,fixed_factor v _ _ hq hn,ht',← e,
      CatZeroCone.inner_smul_right,gram,show ⟪a 0,a 1⟫ = 0 from ort]
    simp

end HeightGeometry
