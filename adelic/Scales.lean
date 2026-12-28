import Height

/-!
# Local pairings at variable scales

A local pairing on the cone uses a scale at each stage of the
ultrapower. Changing those scales can change the pairing.
-/

noncomputable section

open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {x y : X} {a b : ℝ}

/-! ## Concavity before the limit -/

/-- The restriction of the Busemann function to a ray from U
is concave. The two points of the ray lie in one flat sector. -/
private theorem radial {Y : Type*} [CatZeroCone Y] (U y x : Y)
    {a b : ℝ≥0} (hab : a + b = 1) (s t : ℝ≥0) :
    a * (⟪y,U ∔ s • x⟫ - ⟪y,U⟫) + b * (⟪y,U ∔ t • x⟫ - ⟪y,U⟫) ≤
      ⟪y,U ∔ (a * s + b * t) • x⟫ - ⟪y,U⟫ := by
  have split : Splits (a • U) (b • U) x := by
    simp only [Splits, smul_coneAdd_smul, CatZeroCone.inner_smul_right, NNReal.coe_add, add_mul]
  have h := inner_add_inner_le y (a • (U ∔ s • x)) (b • (U ∔ t • x))
  rw [CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right,
    smul_coneAdd, smul_coneAdd, smul_smul, smul_smul,
    coneAdd_smul_coneAdd_coneAdd_smul split, smul_coneAdd_smul, hab, one_smul] at h
  have w : (a : ℝ) + b = 1 := by exact_mod_cast hab
  linarith [congrArg (· * ⟪y,U⟫) w]

/-- The same concavity holds for the pairing of a tower of reductions. -/
theorem tower_concave {L : Type*} [CompleteMetricLattice L]
    {L' : ℕ+ → Type*} [∀ n, CompleteMetricLattice (L' n)]
    (f : ∀ n : ℕ+, MetricLatticeHom L (L' n)) (U : ∀ n, RealFiltration (L' n))
    (y x : RealFiltration L) {a b : ℝ≥0} (hab : a + b = 1) (s t : ℝ≥0) :
    a * (FiltrationPairing.ofTower f U).pair y (s • x) +
      b * (FiltrationPairing.ofTower f U).pair y (t • x) ≤
      (FiltrationPairing.ofTower f U).pair y ((a * s + b * t) • x) := by
  have lim r := FiltrationPairing.tendsto_ofTower ((r : ℝ≥0) • x) y f U
  refine le_of_tendsto_of_tendsto' (((lim s).const_mul _).add ((lim t).const_mul _))
    (lim _) fun n => ?_
  simp only [RealFiltration.map_smul]
  exact radial _ _ _ hab s t

/-- A larger scale reduces the normalized local pairing. -/
theorem base_antitone (v : HeightOneSpectrum (𝓞 F)) (y x : X.M.Filtration)
    {s r : ℝ≥0} (hs : 0 < s) (h : s ≤ r) :
    (X.lattices v).pairing.pair y (r • x) / r ≤
      (X.lattices v).pairing.pair y (s • x) / s := by
  have hr := hs.trans_le h
  have le : (s / r : ℝ≥0) ≤ 1 := (div_le_one hr).mpr h
  have law : ((s / r : ℝ≥0) : ℝ) * (X.lattices v).pairing.pair y (r • x) ≤
      (X.lattices v).pairing.pair y ((s / r : ℝ≥0) • r • x) :=
    by
      have h := tower_concave (fun n : ℕ+ => ((X.lattices v).reduction n).subspaceHom)
        (fun n => PlaceModule.adicFiltration (𝓞 F) Unit _ n) y (r • x)
        (add_tsub_cancel_of_le le) 1 0
      simpa only [zero_smul, one_smul, mul_one, mul_zero, add_zero,
        BusemannPairing.zero_right] using! h
  rw [smul_smul, div_mul_cancel₀ _ hr.ne', NNReal.coe_div, div_mul_eq_mul_div] at law
  rw [le_div_iff₀ (NNReal.coe_pos.mpr hs), div_mul_eq_mul_div, mul_comm _ (s : ℝ)]
  exact law

/-- Almost sure comparison of scales suffices for comparison of pairings. -/
theorem scales_antitone (v : HeightOneSpectrum (𝓞 F)) (y x : X)
    {s r : ℕ → ℝ≥0} (hs : ∀ k, 0 < s k) (hr : ∀ k, 0 < r k)
    (h : ∀ᶠ k in hyperfilter ℕ, s k ≤ r k) :
    ((X.lattices v).pairing.atScales hr).pair y x ≤
      ((X.lattices v).pairing.atScales hs).pair y x := by
  exact le_of_tendsto_of_tendsto
    ((X.lattices v).pairing.tendsto_atScales hr y.represents_out x.represents_out)
    ((X.lattices v).pairing.tendsto_atScales hs y.represents_out x.represents_out)
    (h.mono fun k hk => base_antitone (X := X) v _ _ (hs k) hk)

/-! ## Height of the constant part -/

open RealFiltration ValuedModule

/-- Definable subspaces are dense. The indicator of any subspace
gives a constant family of height zero. -/
private theorem constant_indicator (X : FiltrationCone F) (U : X.M.Sub Unit) :
    HeightLE (X := X) (ofConst (hyperfilter ℕ) (RealFiltration.indicator U)) 0 := by
  refine (X.dense Unit).induction (P := fun S =>
    HeightLE (X := X) (ofConst (hyperfilter ℕ) (RealFiltration.indicator S)) 0) ?_ ?_ U
  · intro S h Λ
    have hs : (RealFiltration.indicator S).StepsIn {A | IsDefinableFrom X.steps A} := by
      intro a
      rw [step_indicator]
      split_ifs
      · exact IsDefinableFrom.top
      · exact h
      · exact IsDefinableFrom.bot
    simp [lipschitzHeight_ofConst hs]
  exact (closed_zero X).preimage
    (isConeEmbedding_ofConst.isometry.continuous.comp continuous_indicator)

/-- A flag with integer jumps is the join of its individual steps
with the common bottom jump placed at minus R. -/
private theorem constant_integer (X : FiltrationCone F) {w : X.M.Filtration}
    {R : ℕ} (hw : w.HasIntegerJumps R) :
    HeightLE (X := X) (ofConst (hyperfilter ℕ) w) 0 := by
  let s := Finset.Ioc (-(R : ℤ)) (R + 1)
  have last : (R : ℤ) + 1 ∈ s := mem_Ioc.mpr (by omega)
  have ne : s.Nonempty := ⟨_,last⟩
  let t (j : ℤ) := ((j : ℝ) + R).toNNReal
  let A (j : ℤ) := (t j • RealFiltration.indicator (w.step j)).shift (-(R : ℝ))
  have level (j : ℤ) (hj : j ∈ s) (a : ℝ) : (A j).step a =
      if a ≤ -(R : ℝ) then ⊤ else if a ≤ (j : ℝ) then w.step j else ⊥ := by
    have pos : 0 < (j : ℝ) + R := by
      have h : -(R : ℝ) < j := by exact_mod_cast (mem_Ioc.mp hj).1
      linarith
    have coe : (t j : ℝ) = (j : ℝ) + R := Real.coe_toNNReal _ pos.le
    have ht : 0 < (t j : ℝ) := coe.symm ▸ pos
    unfold A
    rw [step_shift, step_smul (NNReal.coe_pos.mp ht).ne', step_indicator]
    simp only [div_le_iff₀ ht]
    rw [coe]
    split_ifs <;> first | rfl | exfalso; linarith
  have eq : w = s.sup' ne A := by
    apply le_antisymm
    · intro a
      by_cases lo : a ≤ -(R : ℝ)
      · refine le_trans ?_ (Finset.le_sup' A last a)
        rw [level _ last, ite_eq_left lo]
        exact le_top
      by_cases hi : a ≤ (R : ℝ)
      · have hj : ⌈a⌉ ∈ s := by
          simpa [s, Int.lt_ceil, Int.ceil_le] using
            And.intro (lt_of_not_ge lo) (hi.trans (le_add_of_nonneg_right zero_le_one))
        refine le_trans ?_ (Finset.le_sup' A hj a)
        rw [level _ hj, ite_eq_right lo, ite_eq_left (Int.le_ceil _), hw.step_ceil]
      rw [hw.isBounded.bot a (lt_of_not_ge hi)]
      exact bot_le
    refine Finset.sup'_le ne A fun j hj a => ?_
    rw [level j hj a]
    split_ifs with lo le
    · rw [hw.isBounded.top a lo]
    · exact w.antitone_step le
    exact bot_le
  rw [eq]
  refine Finset.sup'_induction ne A (p := fun a => HeightLE (X := X)
    (ofConst (hyperfilter ℕ) a) 0) ?_ ?_
  · intro a ha b hb
    rw [(Represents.const (a ⊔ b)).unique ((Represents.const a).sup (Represents.const b))
      (fun _ => rfl)]
    intro Λ
    simpa [at_zero ha, at_zero hb] using
      (lipschitzHeight_sup_le (Λ := Λ) (x := ofConst (hyperfilter ℕ) a)
        (y := ofConst (hyperfilter ℕ) b) (A := X))
  intro j _
  let V := RealFiltration.indicator (w.step j)
  have h := (constant_indicator X (w.step j)).smul (t j)
  have hh : HeightLE (X := X) (ofConst (hyperfilter ℕ) (t j • V)) 0 := by
    rw [isConeEmbedding_ofConst.map_smul]
    simpa [V] using h
  unfold A
  rw [(Represents.const ((t j • V).shift (-(R : ℝ)))).unique
    ((Represents.const (t j • V)).shift _) (fun _ => rfl)]
  intro Λ
  exact (lipschitzHeight_shift_le _).trans (hh Λ)

/-- Every constant family has height zero. Definability of its
individual steps is unnecessary. -/
theorem constant_zero (X : FiltrationCone F) (w : X.M.Filtration) :
    HeightLE (X := X) (ofConst (hyperfilter ℕ) w) 0 := by
  have closed := (closed_zero X).preimage (isConeEmbedding_ofConst
    (𝒰 := hyperfilter ℕ) (Z := X.M.Filtration)).isometry.continuous
  refine closure_minimal (Set.Subset.refl _) closed (a := w) ?_
  refine Metric.mem_closure_iff.mpr fun ε pos => ?_
  obtain ⟨t,ht,small⟩ := exists_pos_mul_lt pos (1 + Real.sqrt
    (ValuedLattice.val (⊤ : X.M.Sub Unit)))
  lift t to ℝ≥0 using ht.le
  have hs : ((t⁻¹) • w).StepsIn Set.univ := fun _ => Set.mem_univ _
  obtain ⟨y,_,hy,_,near⟩ := hs.exists_hasIntegerJumps trivial trivial
  refine ⟨t • y,?_,?_⟩
  · change HeightLE (X := X) (ofConst (hyperfilter ℕ) (t • y)) 0
    rw [isConeEmbedding_ofConst.map_smul]
    simpa using (constant_integer X hy).smul t
  grw [← smul_inv_smul₀ (mod_cast ht.ne' : t ≠ 0) w, dist_smul_smul, near, mul_comm, small]

/-! ## Resolution at a suitable scale -/

/-- Fix both filtrations before the limit. The normalized contact
can be made arbitrarily small at this place. -/
theorem base_approximation (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F))
    (y x : X.M.Filtration) {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℝ≥0, 0 < s ∧ ∀ r : ℝ≥0, s ≤ r →
      (X.lattices v).pairing.pair y (r • x) / r < ⟪y,x⟫ + ε := by
  have lim := (X.lattices v).pairing.tendsto_atScales NNReal.factorial_pos
    (Represents.const y) (Represents.const x)
  have val : ((X.lattices v).pairing.atScales NNReal.factorial_pos).pair
      (ofConst _ y) (ofConst _ x) = ⟪y,x⟫ :=
    (no_contact (constant_zero X y) (constant_zero X x) v).trans
      (isConeEmbedding_ofConst.map_inner y x)
  rw [val] at lim
  obtain ⟨k,hk⟩ := (lim.eventually_lt_const (lt_add_of_pos_right _ he)).exists
  exact ⟨_, NNReal.factorial_pos k, fun _ hr => (base_antitone (X := X) v y x
    (NNReal.factorial_pos k) hr).trans_lt hk⟩

/-- A countable list of scales admits a single upper bound for
eventual domination. The extra factor absorbs every fixed multiple. -/
private theorem common_scale (p : ℕ → ℕ → ℝ≥0) :
    ∃ q : ℕ → ℝ≥0, (∀ k, 0 < q k) ∧
      ∀ (i : ℕ) (r : ℝ≥0), ∀ᶠ k in (atTop : Filter ℕ), p i k * r ≤ q k := by
  let q (k : ℕ) := 1 + (∑ i ∈ range (k + 1), p i k) * (k : ℝ≥0)
  refine ⟨q,fun k => by unfold q; positivity,fun i r => ?_⟩
  filter_upwards [eventually_ge_atTop i,
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually (eventually_ge_atTop r)] with k hi hr
  have h : p i k ≤ ∑ j ∈ range (k + 1), p j k :=
    single_le_sum (f := fun j => p j k) (fun _ _ => zero_le) (mem_range.mpr (by omega))
  exact (mul_le_mul' h hr).trans le_add_self

/-- One choice of scales resolves countably many prescribed tests,
at possibly different primes. Every larger choice also works. -/
theorem adapted_scale (X : FiltrationCone F) (v : ℕ → HeightOneSpectrum (𝓞 F))
    (y x : ℕ → X) (p : ℕ → ℕ → ℝ≥0) :
    ∃ q : ℕ → ℝ≥0, (∀ k, 0 < q k) ∧
      (∀ (i : ℕ) (r : ℝ≥0), ∀ᶠ k in (atTop : Filter ℕ), p i k * r ≤ q k) ∧
      ∀ {s : ℕ → ℝ≥0} (hs : ∀ k, 0 < s k), (∀ᶠ k in hyperfilter ℕ, q k ≤ s k) →
      ∀ i, ((X.lattices (v i)).pairing.atScales hs).pair (y i) (x i) = ⟪y i,x i⟫ := by
  choose b _ hb using fun (i k : ℕ) =>
    base_approximation X (v i) ((y i).out k) ((x i).out k)
      (ε := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨q,hq,large⟩ := common_scale (fun i k => p i k + b i k)
  refine ⟨q,hq,fun i r => (large i r).mono fun k h =>
    (mul_le_mul' (show p i k ≤ p i k + b i k from le_self_add) (le_refl r)).trans h,?_⟩
  intro s hs ge i
  have lim := (X.lattices (v i)).pairing.tendsto_atScales hs
    (y i).represents_out (x i).represents_out
  have null : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hi := ((y i).represents_out.tendsto_inner (x i).represents_out).add null
  rw [add_zero] at hi
  refine le_antisymm (le_of_tendsto_of_tendsto lim hi ?_)
    (((X.lattices (v i)).pairing.atScales hs).inner_le_pairing ..)
  filter_upwards [ge, Nat.hyperfilter_le_atTop (large i 1)] with k hk hk'
  rw [mul_one] at hk'
  exact (hb i k _ (le_add_self.trans (hk'.trans hk))).le

/-- A fixed multiplicative change of scale is the same as a change
of depth after the limit. -/
theorem fixed_factor (v : HeightOneSpectrum (𝓞 F)) (y x : X)
    {q : ℕ → ℝ≥0} (hq : ∀ k, 0 < q k) {r : ℝ≥0} (hr : 0 < r) :
    ((X.lattices v).pairing.atScales hq).pair y (r • x) =
      r * ((X.lattices v).pairing.atScales (fun k => mul_pos (hq k) hr)).pair y x := by
  have h := (X.lattices v).pairing.tendsto_atScales (fun k => mul_pos (hq k) hr)
    y.represents_out x.represents_out
  refine tendsto_nhds_unique ((X.lattices v).pairing.tendsto_atScales hq y.represents_out
    (x.represents_out.smul r)) ((h.const_mul (r : ℝ)).congr fun k => ?_)
  dsimp
  rw [smul_smul, ← div_div, mul_div_cancel₀ _ (NNReal.coe_pos.mpr hr).ne']

/-- At any one scale the local pairing can identify two orthogonal
points. The choice of points can depend on the scale. -/
theorem blind_at_scale (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F))
    {q : ℕ → ℝ≥0} (hq : ∀ k, 0 < q k) :
    ∃ y z : X, ‖y‖ ^ 2 = Real.log v.p ∧ ‖z‖ ^ 2 = Real.log v.p ∧
      ⟪y,z⟫ = 0 ∧ Real.log v.p ≤ ((X.lattices v).pairing.atScales hq).pair y z := by
  obtain ⟨x,y,z,_,_,_,ny,nz,hz,_,py,pz⟩ := two_periods X v
  have same : v.pairing.SamePairing y z := by
    have hy : v.pairing.SamePairing y x := by simpa using py 1
    have hz : v.pairing.SamePairing z x := by simpa using pz 1
    exact fun u => (hy u).trans (hz u).symm
  have pair : v.pairing.pair y z = Real.log v.p := by
    rw [← same y, BusemannPairing.pair_self, ny, one_mul]
  let eps (k : ℕ) := (1 : ℝ) / (k + 1 : ℝ)
  let P := (X.lattices v).pairing (ι := Unit)
  have select (k : ℕ) : ∃ a : ℕ, q k ≤ (a.factorial : ℝ≥0) ∧
      dist ‖y.out a‖ ‖y‖ < eps k ∧ dist ‖z.out a‖ ‖z‖ < eps k ∧
      dist ⟪y.out a,z.out a⟫ 0 < eps k ∧
      Real.log v.p - eps k < P.pair (y.out a) ((a.factorial : ℝ≥0) • z.out a) /
        ((a.factorial : ℝ≥0) : ℝ) := by
    have limit := P.tendsto_atScales NNReal.factorial_pos y.represents_out z.represents_out
    change Tendsto _ _ (𝓝 (v.pairing.pair y z)) at limit
    rw [pair] at limit
    have orth := y.represents_out.tendsto_inner z.represents_out
    rw [hz] at orth
    have pos : 0 < eps k := Nat.one_div_pos_of_nat
    apply Eventually.exists (f := (hyperfilter ℕ : Filter ℕ))
    have big : Tendsto (fun a : ℕ => (a.factorial : ℝ≥0)) (hyperfilter ℕ) atTop :=
      NNReal.tendsto_coe_atTop.mp (by simpa using tendsto_factorial_hyperfilter)
    exact (big.eventually (eventually_ge_atTop (q k))).and <|
      (Metric.tendsto_nhds.mp y.represents_out.tendsto_norm _ pos).and <|
      (Metric.tendsto_nhds.mp z.represents_out.tendsto_norm _ pos).and <|
      (Metric.tendsto_nhds.mp orth _ pos).and <|
        limit.eventually_const_lt (sub_lt_self _ pos)
  choose a large hy hnorm hi hp using select
  have null : Tendsto eps (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have close {f : ℕ → ℝ} {c : ℝ} (h : ∀ k, dist (f k) c < eps k) :
      Tendsto f (hyperfilter ℕ) (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    exact (null.eventually_lt_const he).mono fun k hk => (h k).trans hk
  have ly := close (f := fun k => ‖y.out (a k)‖) hy
  have lz := close (f := fun k => ‖z.out (a k)‖) hnorm
  let Y : X := ofFamily (hyperfilter ℕ) fun k => y.out (a k)
  let Z : X := ofFamily (hyperfilter ℕ) fun k => z.out (a k)
  have rY : Represents (fun k => y.out (a k)) Y := ⟨ly.isBoundedUnder_le,rfl⟩
  have rZ : Represents (fun k => z.out (a k)) Z := ⟨lz.isBoundedUnder_le,rfl⟩
  refine ⟨Y,Z,by rwa [tendsto_nhds_unique rY.tendsto_norm ly],
    by rwa [tendsto_nhds_unique rZ.tendsto_norm lz],
    tendsto_nhds_unique (rY.tendsto_inner rZ) (close hi),?_⟩
  have low := (tendsto_const_nhds (x := Real.log v.p)).sub null
  rw [sub_zero] at low
  exact le_of_tendsto_of_tendsto' low (P.tendsto_atScales hq rY rZ)
    fun k => (hp k).le.trans (base_antitone (X := X) v _ _ (hq k) (large k))

/-- Any family with a common upper bound misses two orthogonal
points at every real depth, in both slots of the pairing. -/
theorem bounded_failure {I : Type*} (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F))
    (p : I → ℕ → ℝ≥0) (hp : ∀ i k, 0 < p i k)
    (upper : ∃ Q : ℕ → ℝ≥0, ∀ i, ∀ᶠ k in hyperfilter ℕ, p i k ≤ Q k) :
    ∃ y z : X, ‖y‖ ^ 2 = Real.log v.p ∧ ‖z‖ ^ 2 = Real.log v.p ∧ ⟪y,z⟫ = 0 ∧
      ∀ i, let B : BusemannPairing X 1 := (X.lattices v).pairing.atScales (hp i)
           (∀ r : ℝ≥0, B.SamePairing (r • y) (r • z)) ∧
           (∀ u, B.pair y u = B.pair z u) := by
  obtain ⟨Q,hQ⟩ := upper
  obtain ⟨q,hq,large⟩ := common_scale (fun _ => Q)
  obtain ⟨y,z,ny,nz,hz,eq⟩ := blind_at_scale X v hq
  refine ⟨y,z,ny,nz,hz,fun i => ?_⟩
  let B : BusemannPairing X 1 := (X.lattices v).pairing.atScales (hp i)
  have act (r : ℝ≥0) : B.SamePairing (r • y) (r • z) := by
    rcases eq_zero_or_pos r with hr | hr
    · rw [hr,zero_smul,zero_smul]
      exact fun _ => rfl
    have h := eq.trans (scales_antitone v y z (fun k => mul_pos (hp i k) hr) hq (by
      filter_upwards [hQ i, Nat.hyperfilter_le_atTop (large 0 r)] with k hi hk
      exact (mul_le_mul' hi (le_refl r)).trans hk))
    apply B.samePairing_of_norm_sq_add_le
    unfold B
    rw [BusemannPairing.smul_left, fixed_factor v y z (hp i) hr,
      CatZeroCone.norm_smul, CatZeroCone.norm_smul, mul_pow, mul_pow, ny, nz]
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (r : ℝ))]
  exact ⟨act,(ray_iff_row B).mp act⟩

/-- No countable list of scales at one fixed prime separates the
whole cone. This includes lists chosen from the model itself. -/
theorem countable_failure (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ → ℕ → ℝ≥0) (hp : ∀ i k, 0 < p i k) :
    ∃ y z : X, ‖y‖ ^ 2 = Real.log v.p ∧ ‖z‖ ^ 2 = Real.log v.p ∧ ⟪y,z⟫ = 0 ∧
      ∀ i, let B : BusemannPairing X 1 := (X.lattices v).pairing.atScales (hp i)
           (∀ r : ℝ≥0, B.SamePairing (r • y) (r • z)) ∧
           (∀ u, B.pair y u = B.pair z u) := by
  obtain ⟨q,_,large⟩ := common_scale p
  exact bounded_failure X v p hp ⟨q,fun i => Nat.hyperfilter_le_atTop
    (by simpa using large i 1)⟩

/-- A set of scales separates points at a single place exactly when
the scales are cofinal for the order of the ultrafilter. -/
theorem separates_iff_cofinal {I : Type*} (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F))
    (p : I → ℕ → ℝ≥0) (hp : ∀ i k, 0 < p i k) :
    (∀ y z : X, (∀ i, ∀ u, ((X.lattices v).pairing.atScales (hp i)).pair y u =
      ((X.lattices v).pairing.atScales (hp i)).pair z u) → y = z) ↔
    ∀ q : ℕ → ℝ≥0, ∃ i, ∀ᶠ k in hyperfilter ℕ, q k ≤ p i k := by
  constructor
  · intro separates q
    by_contra contra
    have low (i) : ∀ᶠ k in hyperfilter ℕ, p i k ≤ q k :=
      (Ultrafilter.eventually_not.mpr (not_exists.mp contra i)).mono fun _ h => le_of_not_ge h
    obtain ⟨y,z,ny,_,orth,rows⟩ := bounded_failure X v p hp ⟨q,low⟩
    rw [← separates y z (fun i => (rows i).2), CatZeroCone.inner_self, ny] at orth
    exact (Real.log_pos (by exact_mod_cast v.prime_p.one_lt : (1 : ℝ) < v.p)).ne' orth
  intro cofinal y z h
  have eq (u : X) : ⟪y,u⟫ = ⟪z,u⟫ := by
    let w (n : ℕ) := if n = 0 then y else z
    obtain ⟨q,_,_,resolve⟩ := adapted_scale X (fun _ => v) w (fun _ => u) 0
    obtain ⟨i,hi⟩ := cofinal q
    have left := resolve (hp i) hi 0
    have right := resolve (hp i) hi 1
    simpa [w] using (left.symm.trans ((h i u).trans right))
  exact CatZeroCone.ext_inner_right eq

/-- A cofinal family reconstructs the inner product as a minimum.
For each prescribed countable collection, one member attains all
the minima together, also when the place varies. -/
theorem simultaneous_minimum {I : Type*} (X : FiltrationCone F)
    (p : I → ℕ → ℝ≥0) (hp : ∀ i k, 0 < p i k)
    (cofinal : ∀ q : ℕ → ℝ≥0, ∃ i, ∀ᶠ k in hyperfilter ℕ, q k ≤ p i k)
    (v : ℕ → HeightOneSpectrum (𝓞 F)) (y x : ℕ → X) :
    ∃ i, ∀ n,
      ((X.lattices (v n)).pairing.atScales (hp i)).pair (y n) (x n) = ⟪y n,x n⟫ ∧
      IsLeast (Set.range fun j => ((X.lattices (v n)).pairing.atScales (hp j)).pair (y n) (x n))
        ⟪y n,x n⟫ := by
  obtain ⟨q,_,_,resolve⟩ := adapted_scale X v y x 0
  obtain ⟨i,hi⟩ := cofinal q
  refine ⟨i,fun n => ⟨resolve (hp i) hi n,⟨i,resolve (hp i) hi n⟩,?_⟩⟩
  rintro _ ⟨j,rfl⟩
  exact ((X.lattices (v n)).pairing.atScales (hp j)).inner_le_pairing ..

/-- One scale works for the complete image of a separable space at
every finite place. Every greater scale has the same property. -/
theorem separable_resolution (X : FiltrationCone F)
    {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z] [Nonempty Z]
    (f : Z → X) (hf : Continuous f) (p : ℕ → ℕ → ℝ≥0) :
    ∃ q : ℕ → ℝ≥0, (∀ k, 0 < q k) ∧
      (∀ (i : ℕ) (r : ℝ≥0), ∀ᶠ k in (atTop : Filter ℕ), p i k * r ≤ q k) ∧
      ∀ {s : ℕ → ℝ≥0} (hs : ∀ k, 0 < s k), (∀ᶠ k in hyperfilter ℕ, q k ≤ s k) →
      ∀ v : HeightOneSpectrum (𝓞 F), ∀ y x : Z,
        ((X.lattices v).pairing.atScales hs).pair (f y) (f x) = ⟪f y,f x⟫ := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq Z
  rcases isEmpty_or_nonempty (HeightOneSpectrum (𝓞 F)) with none | some
  · obtain ⟨q,hq,large⟩ := common_scale p
    exact ⟨q,hq,large,fun _ _ v => isEmptyElim v⟩
  let D := HeightOneSpectrum (𝓞 F) × ℕ × ℕ
  obtain ⟨e,he⟩ := (Set.countable_univ (α := D)).exists_eq_range Set.univ_nonempty
  obtain ⟨q,hq,large,resolve⟩ := adapted_scale X (fun n => (e n).1)
    (fun n => f (d (e n).2.1)) (fun n => f (d (e n).2.2)) p
  refine ⟨q,hq,large,?_⟩
  intro s hs ge v y x
  let B : BusemannPairing X 1 := (X.lattices v).pairing.atScales hs
  have all (i j : ℕ) : B.pair (f (d i)) (f (d j)) = ⟪f (d i),f (d j)⟫ := by
    obtain ⟨n,hn⟩ := (show (v,i,j) ∈ Set.range e by rw [← he]; trivial)
    have h := resolve hs ge n
    rw [hn] at h
    exact h
  refine hd.induction_on (p := fun a => B.pair (f a) (f x) = ⟪f a,f x⟫) y
    (isClosed_eq ((B.continuous_pair _).comp hf) (by fun_prop)) fun i => ?_
  have c : Continuous fun u => B.pair (f (d i)) u :=
    (LipschitzWith.of_le_add_mul' ‖f (d i)‖ fun u w => by
      simpa only [one_mul, sub_le_iff_le_add', add_comm] using
        B.pair_sub_pair_le_mul_dist_right (f (d i)) u w).continuous
  exact hd.induction_on (p := fun b => B.pair (f (d i)) (f b) = ⟪f (d i),f b⟫) x
    (isClosed_eq (c.comp hf) (by fun_prop)) (all i)

end HeightGeometry
