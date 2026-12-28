import Rate

/-!
# From the exchange inequality to subadditivity

Each exchange preserves the sum. Opposite translations then reduce the
maximum difference of the jumps by a factor of two. The Lipschitz
envelope passes the resulting inequality to arbitrary points.

The argument starts from the inequality for meets and joins.
It uses neither subadditivity of height nor the pencil law.
-/

noncomputable section

open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {x y : X} {a b : ℝ}

open RealFiltration ValuedModule Discrete

variable {T : X → ℝ} {Λ : ℝ≥0}

/-! ## Translation of a witness -/

/-- A common change of origin costs zero in the limiting height.
The proof uses the integral that defines height. -/
theorem move_height (hx : HeightLE x a) (t : ℝ) :
    HeightLE (x.shift t) a := by
  have big : Tendsto (fun k : ℕ => (k.factorial : ℝ≥0)) (hyperfilter ℕ) atTop :=
    NNReal.tendsto_coe_atTop.mp (by simpa using tendsto_factorial_hyperfilter)
  exact (Rate.factorial ..).mp (Rate.At.shift NNReal.factorial_pos big
    ((Rate.factorial ..).mpr hx) t)

/-- Opposite translations cancel in the sum of the local terms. -/
theorem move_local (hT : IsLocalSum Λ T) (x y : X) (t : ℝ) :
    T (x.shift t) + T (y.shift (-t)) = T x + T y := by
  obtain ⟨s,u,_,rfl⟩ := hT
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [HeightOneSpectrum.pairing, FiltrationPairing.atScales_shift_left]
  ring


/-! ## Exchange and the midpoint -/

private theorem shift_add (x : X) (s t : ℝ) :
    (x.shift s).shift t = x.shift (s + t) :=
  ((x.represents_out.shift s).shift t).unique (x.represents_out.shift _)
    (fun _ => RealFiltration.shift_shift ..)

private theorem shift_zero_eq (x : X) : x.shift 0 = x :=
  (x.represents_out.shift 0).unique x.represents_out (fun _ => RealFiltration.shift_zero _)

private theorem shift_mono (t : ℝ) (le : x ≤ y) : x.shift t ≤ y.shift t := by
  obtain ⟨_,_,hx,hy,h⟩ := exists_represents_le le
  exact (hx.shift t).le (hy.shift t) fun k r => h k (r - t)

private theorem shift_inf (x y : X) (r : ℝ) :
    (x ⊓ y).shift r = x.shift r ⊓ y.shift r :=
  ((x.represents_out.inf y.represents_out).shift r).unique
    ((x.represents_out.shift r).inf (y.represents_out.shift r)) fun _ => by
      ext t
      simp only [step_shift, step_inf]

theorem same_sum (x y : X) : (x ⊓ y) ∔ (x ⊔ y) = x ∔ y :=
  ((x.represents_out.inf y.represents_out).coneAdd
    (x.represents_out.sup y.represents_out)).unique
      (x.represents_out.coneAdd y.represents_out) fun _ => RealFiltration.inf_coneAdd_sup ..

private theorem balanced_sum (x y : X) (t : ℝ) :
    x.shift t ∔ y.shift (-t) = x ∔ y :=
  ((x.represents_out.shift t).coneAdd (y.represents_out.shift (-t))).unique
    (x.represents_out.coneAdd y.represents_out) fun _ => by
      rw [RealFiltration.shift_coneAdd_shift, add_neg_cancel, RealFiltration.shift_zero]

/-- The shifted meet and join have the same sum as the inputs.
The maximum difference between jumps decreases by a factor of two. -/
theorem balance_step {r : ℝ} (hr : 0 ≤ r) (h : x ≤ y.shift r) (h' : y ≤ x.shift r) :
    let u := (x ⊓ y).shift (r/4)
    let v := (x ⊔ y).shift (-(r/4))
    u ∔ v = x ∔ y ∧ u ≤ v.shift (r/2) ∧ v ≤ u.shift (r/2) := by
  refine ⟨(balanced_sum ..).trans (same_sum ..), ?_, ?_⟩
  · rw [shift_add, show -(r / 4) + r / 2 = r / 4 by ring]
    exact shift_mono _ inf_le_sup
  have grow (z : X) : z ≤ z.shift r := by
    exact z.represents_out.le (z.represents_out.shift _) fun k t =>
      (z.out k).antitone_step (sub_le_self _ hr)
  have bound : x ⊔ y ≤ (x ⊓ y).shift r := by
    rw [shift_inf]
    exact sup_le (le_inf (grow _) h) (le_inf h' (grow _))
  rw [shift_add, show r / 4 + r / 2 = r + -(r / 4) by ring, ← shift_add]
  exact shift_mono _ bound

/-- The operation also respects the budget for the modified lattices. -/
theorem halve (hT : IsLocalSum Λ T) (hx : HeightLE x a) (hy : HeightLE y b)
    {r : ℝ} (hr : 0 ≤ r) (h : x ≤ y.shift r) (h' : y ≤ x.shift r) :
    ∃ u v : X, ∃ c d : ℝ, HeightLE u c ∧ HeightLE v d ∧
      u ∔ v = x ∔ y ∧ u ≤ v.shift (r/2) ∧ v ≤ u.shift (r/2) ∧
      c - T u + (d - T v) ≤ a - T x + (b - T y) := by
  obtain ⟨c,d,hc,hd,cost⟩ := exchange hT hx hy
  obtain ⟨eq,left,right⟩ := balance_step hr h h'
  refine ⟨(x ⊓ y).shift (r/4), (x ⊔ y).shift (-(r/4)), c, d, move_height hc _,
    move_height hd _, eq, left, right, ?_⟩
  unfold submodularGap at cost
  linarith [move_local hT (x ⊓ y) (x ⊔ y) (r/4)]


theorem dist_bound {r : ℝ} (hr : 0 ≤ r) (h : x ≤ y.shift r)
    (h' : y ≤ x.shift r) : dist x y ≤ 2 * r := by
  have part (p q : X) (hp : p ≤ q.shift r) : dist p (p ⊓ q) ≤ r := by
    have m := IsSortingLattice.dist_inf_le p p (q.shift r) q
    rw [inf_eq_left.mpr hp,dist_self,zero_add] at m
    apply m.trans
    rw [Ultralimit.shift, coneAdd_comm, dist_coneAdd_self, isConeEmbedding_ofConst.norm_map,
      norm_const, abs_of_nonneg hr]
    simp
  have b := part y x h'
  rw [inf_comm, dist_comm] at b
  linarith [part x y h,dist_triangle x (x ⊓ y) y]

private theorem move_bound (hT : IsLocalSum Λ T) (hx : HeightLE x a) :
    lipschitzHeight Λ x T ≤ a - T x := by
  have bound := hT.lipschitzHeight_le_sub (x := x) (Λ := 0)
  simpa using bound.trans (sub_le_sub (hx (0 + 2 * Λ)) (le_refl (T x)))

/-- After n exchanges the remaining error is bounded by a geometric
sequence. The same parameter Λ works for all n. -/
theorem after_exchanges (hT : IsLocalSum Λ T) (hx : HeightLE x a) (hy : HeightLE y b)
    {r : ℝ} (hr : 0 ≤ r) (h : x ≤ y.shift r) (h' : y ≤ x.shift r) (n : ℕ) :
    lipschitzHeight Λ (x ∔ y) T ≤
      a - T x + (b - T y) + (2 * Λ * r) * ((1:ℝ)/2)^n := by
  induction n generalizing x y a b r with
  | zero =>
    have both (p q : X) {c : ℝ} (hc : HeightLE p c) (d : dist p q ≤ 2 * r) :
        lipschitzHeight Λ (p ∔ q) T ≤ 2 * (c - T p) + Λ * (2 * r) := by
      have m := lipschitzHeight_le_add_dist (T := T) (Λ := Λ) (x := p ∔ q)
        (y := p ∔ p)
      have s := dist_coneAdd_coneAdd_le p q p p
      rw [dist_self,zero_add,dist_comm q p] at s
      have dbl : p ∔ p = (2 : ℝ≥0) • p := by
        simpa only [one_smul, one_add_one_eq_two] using smul_coneAdd_smul 1 1 p
      rw [dbl, lipschitzHeight_smul, NNReal.coe_two] at m
      rw [dbl] at s
      linarith [move_bound hT hc, mul_le_mul_of_nonneg_left (s.trans d) Λ.coe_nonneg]
    have left := both x y hx (dist_bound hr h h')
    have right := both y x hy (dist_bound hr h' h)
    rw [coneAdd_comm] at right
    rw [pow_zero]
    linarith
  | succ n ih =>
    obtain ⟨u,v,c,d,hu,hv,eq,le,le',cost⟩ := halve hT hx hy hr h h'
    rw [← eq, pow_succ]
    linarith [ih hu hv (div_nonneg hr zero_le_two) le le']

/-- A witness lies between two constant filtrations. -/
private theorem width {R : ℕ} {w : ℕ → X.M.Filtration}
    (h : IsDefinableApproximation R x w) :
    ∃ r : ℝ, 0 ≤ r ∧ x ≤ (0 : X).shift r ∧ (0 : X).shift (-r) ≤ x := by
  have bd (k : ℕ) : ((k.factorial : ℝ≥0)⁻¹ • w k).IsBounded R :=
    ((h.hasIntegerJumps k).isBounded.smul _).mono (by simp [NeZero.ne])
  refine ⟨R, by positivity, ?_, ?_⟩
  · exact h.represents.le (Represents.zero.shift _) fun k => (bd k).2
  exact (Represents.zero.shift _).le h.represents fun k => (bd k).1

theorem approximation_width {R S : ℕ} {w z : ℕ → X.M.Filtration}
    (hu : IsDefinableApproximation R x w) (hv : IsDefinableApproximation S y z) :
    ∃ r : ℝ, 0 ≤ r ∧ x ≤ y.shift r ∧ y ≤ x.shift r := by
  obtain ⟨s,hs,hsu,hsl⟩ := width hu
  obtain ⟨t,ht,htu,htl⟩ := width hv
  refine ⟨s+t,add_nonneg hs ht,?_,?_⟩
  · have hh := shift_mono (s+t) htl
    rw [shift_add, show -t + (s+t) = s by ring] at hh
    exact hsu.trans hh
  have hh := shift_mono (s+t) hsl
  rw [shift_add, show -s + (s+t) = t by ring] at hh
  exact htu.trans hh

theorem witness_width (hu : (x,a) ∈ heightWitnesses X) (hv : (y,b) ∈ heightWitnesses X) :
    ∃ r : ℝ, 0 ≤ r ∧ x ≤ y.shift r ∧ y ≤ x.shift r := by
  obtain ⟨_,_,hw,_⟩ := hu
  obtain ⟨_,_,hz,_⟩ := hv
  exact approximation_width hw hz

/-- Subadditivity of the moved height follows from exchange on
the closed set of height bounds. This covers the full envelope,
including inputs that have no finite height. -/
theorem subadditive_from_exchange (hT : IsLocalSum Λ T) (x y : X) :
    lipschitzHeight Λ (x ∔ y) T ≤ lipschitzHeight Λ x T + lipschitzHeight Λ y T := by
  refine le_ciInf_add_ciInf fun ⟨⟨u,c⟩,hu⟩ ⟨⟨v,d⟩,hv⟩ => ?_
  obtain ⟨r,hr,h,h'⟩ := witness_width hu hv
  have p := after_exchanges hT (height_iff_closure.mpr (subset_closure hu))
    (height_iff_closure.mpr (subset_closure hv)) hr h h'
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (2 * Λ * r)).const_add (c - T u + (d - T v))
  have bound : lipschitzHeight Λ (u ∔ v) T ≤ c - T u + (d - T v) := by
    simpa only [mul_zero, add_zero] using ge_of_tendsto' lim p
  grw [lipschitzHeight_le_add_dist (y := u ∔ v), bound, dist_comm, dist_coneAdd_coneAdd_le]
  linarith

/-- The two-input product inequality, with the original slope
change, now needs only the exchange law and translation. -/
theorem product_from_exchange {G : ℝ≥0} (hT : IsLocalSum G T) (x y : X) (Λ : ℝ≥0) :
    lipschitzHeight Λ (x ∔ y) + (T x + T y - T (x ∔ y)) ≤
      lipschitzHeight (Λ + 2*G) x + lipschitzHeight (Λ + 2*G) y := by
  have m : IsLocalSum (Λ + G) T := inferInstance
  linarith [hT.sub_le_lipschitzHeight (Λ := Λ) (x := x ∔ y),
    subadditive_from_exchange m x y, hT.lipschitzHeight_le_sub (Λ := Λ) (x := x),
    hT.lipschitzHeight_le_sub (Λ := Λ) (x := y)]

/-- The gap for the meet and join is the difference of two
gains. The two inputs in each gain have the same sum. -/
theorem exchange_from_gains (T : X → ℝ) (x y : X) :
    submodularGap T x y =
      (T x + T y - T (x ∔ y)) -
      (T (x ⊓ y) + T (x ⊔ y) - T ((x ⊓ y) ∔ (x ⊔ y))) := by
  rw [same_sum, submodularGap]
  ring


/-- The finite-sum bound with approximation errors. Any sum of
local tests is allowed. Its actual norm bound determines the cost
of the errors. -/
theorem finite_from_exchange {ι : Type} [Fintype ι] {z : ι → X} {D r : ι → ℝ}
    {G : ℝ≥0} (hT : IsLocalSum G T)
    (hz : ∀ i, NearHeightLE (r i) (z i) (D i)) {o : X} (ho : HeightLE o 0) :
    let W := coneSum .univ z ∔ o
    NearHeightLE (∑ i, r i) W ((∑ i, (D i + 2 * (G * r i))) -
      ((∑ i, T (z i)) + T o - T W)) := by
  intro W Λ
  have loc : IsLocalSum (Λ + G) T := inferInstance
  let H (w) := lipschitzHeight (Λ + G) w T
  have bound (s : Finset ι) : H (coneSum s z) ≤ ∑ i ∈ s, H (z i) := by
    refine coneSum_induction_on (P := fun t u => H u ≤ ∑ i ∈ t, H (z i))
      s lipschitzHeight_zero.le ?_
    intro i _ t hi x ih
    rw [sum_cons]
    exact (subadditive_from_exchange loc _ _).trans (add_le_add le_rfl ih)
  have each (i) : H (z i) ≤ D i + (Λ + 2 * (G:ℝ)) * r i - T (z i) := by
    simpa using hT.lipschitzHeight_le_sub.trans
      (sub_le_sub (hz i (Λ + 2 * G)) (le_refl (T (z i))))
  have total : H W ≤ (∑ i, (D i + (Λ + 2 * (G:ℝ)) * r i - T (z i))) + (0 - T o) :=
    (subadditive_from_exchange loc _ _).trans (add_le_add
      ((bound _).trans (sum_le_sum fun i _ => each i)) (move_bound loc ho))
  have le := hT.sub_le_lipschitzHeight (x := W) (Λ := Λ) |>.trans total
  simp only [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum] at le ⊢
  linarith

end HeightGeometry
