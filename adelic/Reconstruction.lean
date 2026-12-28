import Balance
import Reciprocity

/-!
# Recovery of the local pairing from exchange gaps

A fixed sequence of shifted meets and joins works for every test.
The partial sums telescope. Their errors have a geometric bound.
The first variation recovers the pairing on the domain of height.
-/

noncomputable section

open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {x y : X} {a b : ℝ}

/-- Compare the two inputs, translate the lower one up and the
upper one down. The initial width is r. -/
def balance (x y : X) (r : ℝ) : ℕ → X × X
  | 0 => (x,y)
  | n+1 =>
    let p := balance x y r n
    let t := r * ((1:ℝ)/2)^n / 4
    ((p.1 ⊓ p.2).shift t, (p.1 ⊔ p.2).shift (-t))

variable {r : ℝ} (hr : 0 ≤ r) (h : x ≤ y.shift r) (h' : y ≤ x.shift r)

include hr h h' in
theorem balance_estimate (n : ℕ) :
    let p := balance x y r n
    let d := r * ((1:ℝ)/2)^n
    p.1 ∔ p.2 = x ∔ y ∧ p.1 ≤ p.2.shift d ∧ p.2 ≤ p.1.shift d := by
  induction n with
  | zero => simpa [balance] using And.intro h h'
  | succ n ih =>
    obtain ⟨hs,hl,hu⟩ := ih
    obtain ⟨he,hl',hu'⟩ := balance_step (by positivity) hl hu
    rw [balance, pow_succ, ← mul_assoc, mul_one_div]
    exact ⟨he.trans hs,hl',hu'⟩

variable {K : ℝ≥0} {T : X → ℝ} (lip : LipschitzWith K T)
    (double : ∀ p, T (p ∔ p) = 2 * T p)
    (move : ∀ (p q : X) (t : ℝ), T (p.shift t) + T (q.shift (-t)) = T p + T q)

include move in
theorem telescope (n : ℕ) :
    let p := balance x y r
    (∑ i ∈ range n, submodularGap T (p i).1 (p i).2) =
      T x + T y - (T (p n).1 + T (p n).2) := by
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    dsimp only at *
    rw [sum_range_succ, ih, balance]
    dsimp only
    rw [move, submodularGap]
    ring

include hr h h' lip double move in
/-- A finite number of exchange gaps approximates a sum gain.
The estimate is uniform in the points at fixed width. -/
theorem gain_approximation (n : ℕ) :
    let p := balance x y r
    |(∑ i ∈ range n, submodularGap T (p i).1 (p i).2) -
      (T x + T y - T (x ∔ y))| ≤ 4 * K * r * ((1:ℝ)/2)^n := by
  dsimp only
  rw [telescope move]
  let u := (balance x y r n).1
  let w := (balance x y r n).2
  obtain ⟨eq,le,le'⟩ := balance_estimate hr h h' n
  have d : dist u w ≤ 2 * (r * ((1:ℝ)/2)^n) := dist_bound (by positivity) le le'
  have ds : dist (x ∔ y) (u ∔ u) ≤ dist u w := by
    rw [← eq]
    simpa [dist_comm w u] using dist_coneAdd_coneAdd_le u w u u
  have a := lip.le_add_mul (x ∔ y) (u ∔ u)
  have b := lip.le_add_mul (u ∔ u) (x ∔ y)
  have c := lip.le_add_mul u w
  have e := lip.le_add_mul w u
  rw [double] at a b
  rw [dist_comm] at b e
  have lt := mul_le_mul_of_nonneg_left d K.coe_nonneg
  have lt' := mul_le_mul_of_nonneg_left ds K.coe_nonneg
  change |T x + T y - (T u + T w) - (T x + T y - T (x ∔ y))| ≤ _
  rw [abs_le]
  constructor <;> linarith

include hr h h' lip double move in
theorem gain_series :
    let p := balance x y r
    Tendsto (fun n => ∑ i ∈ range n, submodularGap T (p i).1 (p i).2)
      atTop (𝓝 (T x + T y - T (x ∔ y))) := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (4 * K * r)
  rw [mul_zero] at lim
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [lim.eventually_lt_const pos] with n hn
  rw [Real.dist_eq]
  exact (gain_approximation hr h h' lip double move n).trans_lt hn


/-! ## Uniqueness -/

variable {ν : ℝ} {B C : BusemannPairing X ν}

private theorem pair_lipschitz (B : BusemannPairing X ν) (w : X) :
    LipschitzWith (ν * ‖w‖).toNNReal (fun z => B.pair z w) := by
  refine LipschitzWith.of_le_add_mul _ fun u v => ?_
  rw [Real.coe_toNNReal _ (mul_nonneg B.weight_nonneg (CatZeroCone.norm_nonneg w))]
  linarith [B.pair_sub_pair_le_mul_dist_left u v w]

private theorem pair_double (B : BusemannPairing X ν) (w z : X) :
    B.pair (z ∔ z) w = 2 * B.pair z w := by
  have dbl : z ∔ z = (2 : ℝ≥0) • z := by
    simpa only [one_smul,one_add_one_eq_two] using smul_coneAdd_smul 1 1 z
  rw [dbl,B.smul_left,NNReal.coe_two]


private theorem height_path (hx : HeightLE x a) (hy : HeightLE y b) (r : ℝ) (n : ℕ) :
    let p := balance x y r n
    ∃ c d, HeightLE p.1 c ∧ HeightLE p.2 d := by
  induction n with
  | zero => exact ⟨a,b,hx,hy⟩
  | succ n ih =>
    obtain ⟨c,d,hc,hd⟩ := ih
    obtain ⟨e,f,he,hf,_⟩ := exchange (G := 0) (T := 0) inferInstance hc hd
    rw [balance]
    exact ⟨e,f,move_height he _,move_height hf _⟩

private theorem dense_inputs {z : X} (hz : z ∈ closure {u : X | ∃ c, HeightLE u c}) :
    z ∈ closure {u : X | ∃ c, (u,c) ∈ heightWitnesses X} := by
  refine closure_minimal ?_ isClosed_closure hz
  rintro u ⟨c,hc⟩
  have sub : Prod.fst '' heightWitnesses X ⊆ {u : X | ∃ c, (u,c) ∈ heightWitnesses X} := by
    rintro _ ⟨⟨p,d⟩,hp,rfl⟩
    exact ⟨d,hp⟩
  have m : u ∈ Prod.fst '' closure (heightWitnesses X) := ⟨(u,c), height_iff_closure.mp hc, rfl⟩
  exact closure_mono sub (image_closure_subset_closure_image continuous_fst m)

/-- An inequality on exchange gaps implies the same inequality
on gains throughout the closure of the finite-height locus. -/
theorem gain_order {w : X}
    (mB : ∀ (u v : X) (t : ℝ), B.pair (u.shift t) w + B.pair (v.shift (-t)) w =
      B.pair u w + B.pair v w)
    (mC : ∀ (u v : X) (t : ℝ), C.pair (u.shift t) w + C.pair (v.shift (-t)) w =
      C.pair u w + C.pair v w)
    (gaps : ∀ u v : X, ∀ c d, HeightLE u c → HeightLE v d →
      submodularGap (B.pair · w) u v ≤ submodularGap (C.pair · w) u v)
    (hx : x ∈ closure {u : X | ∃ c, HeightLE u c})
    (hy : y ∈ closure {u : X | ∃ c, HeightLE u c}) :
    B.pair x w + B.pair y w - B.pair (x ∔ y) w ≤
      C.pair x w + C.pair y w - C.pair (x ∔ y) w := by
  let S := {u : X | ∃ c, (u,c) ∈ heightWitnesses X}
  have both : (x,y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨dense_inputs hx,dense_inputs hy⟩
  let f (D : BusemannPairing X ν) (p : X × X) :=
    D.pair p.1 w + D.pair p.2 w - D.pair (p.1 ∔ p.2) w
  have cont (D : BusemannPairing X ν) : Continuous (f D) := by
    have add : Continuous (fun p : X × X => p.1 ∔ p.2) := by fun_prop
    exact (((D.continuous_pair w).comp continuous_fst).add
      ((D.continuous_pair w).comp continuous_snd)).sub ((D.continuous_pair w).comp add)
  change (x,y) ∈ {p | f B p ≤ f C p}
  refine closure_minimal ?_ (isClosed_le (cont B) (cont C)) both
  rintro ⟨u,v⟩ ⟨⟨a,hu⟩,⟨b,hv⟩⟩
  obtain ⟨r,hr,h,h'⟩ := witness_width hu hv
  have left := gain_series hr h h' (pair_lipschitz B w) (pair_double B w) mB
  have right := gain_series hr h h' (pair_lipschitz C w) (pair_double C w) mC
  change f B (u,v) ≤ f C (u,v)
  apply le_of_tendsto_of_tendsto' left right
  intro n
  apply sum_le_sum
  intro i _
  obtain ⟨c,d,hc,hd⟩ := height_path (height_iff_closure.mpr (subset_closure hu))
    (height_iff_closure.mpr (subset_closure hv)) r i
  exact gaps _ _ _ _ hc hd


/-- The comparison survives the first variation. A one-sided
comparison of gaps already gives the order of the pairings. -/
theorem pair_order {w : X}
    (mB : ∀ (u v : X) (t : ℝ), B.pair (u.shift t) w + B.pair (v.shift (-t)) w =
      B.pair u w + B.pair v w)
    (mC : ∀ (u v : X) (t : ℝ), C.pair (u.shift t) w + C.pair (v.shift (-t)) w =
      C.pair u w + C.pair v w)
    (gaps : ∀ u v : X, ∀ c d, HeightLE u c → HeightLE v d →
      submodularGap (B.pair · w) u v ≤ submodularGap (C.pair · w) u v)
    (hx : x ∈ closure {u : X | ∃ c, HeightLE u c})
    (hw : w ∈ closure {u : X | ∃ c, HeightLE u c}) :
    B.pair x w ≤ C.pair x w := by
  have scaled (s : ℝ≥0) : s • x ∈ closure {u : X | ∃ c, HeightLE u c} := by
    let S := {u : X | ∃ c, HeightLE u c}
    have sub : (fun z : X => s • z) '' S ⊆ S := by
      rintro _ ⟨z,⟨d,hd⟩,rfl⟩
      exact ⟨s*d, by simpa using hd.smul s⟩
    exact closure_mono sub (image_closure_subset_closure_image (by fun_prop) ⟨x,hx,rfl⟩)
  have e : B.excess x w ≤ C.excess x w :=
    le_of_tendsto_of_tendsto' (gain_limit B x w) (gain_limit C x w) fun s =>
      div_le_div_of_nonneg_right (gain_order mB mC gaps (scaled s) hw) s.coe_nonneg
  exact (sub_le_sub_iff_right _).mp e

/-- At a fixed test point in the closed domain the exchange
gaps on finite-height inputs determine the entire local column
on that domain. The two scales and the primes may differ. -/
theorem pairing_iff_gaps (v v' : HeightOneSpectrum (𝓞 F)) {q q' : ℕ → ℝ≥0}
    (hq : ∀ k, 0 < q k) (hq' : ∀ k, 0 < q' k) {w : X}
    (hw : w ∈ closure {u : X | ∃ c, HeightLE u c}) :
    let P : BusemannPairing X 1 := (X.lattices v).pairing.atScales hq
    let Q : BusemannPairing X 1 := (X.lattices v').pairing.atScales hq'
    (∀ u : X, u ∈ closure {z : X | ∃ c, HeightLE z c} → P.pair u w = Q.pair u w) ↔
      ∀ u z : X, ∀ a b, HeightLE u a → HeightLE z b →
        submodularGap (P.pair · w) u z = submodularGap (Q.pair · w) u z := by
  intro P Q
  have mP (u z : X) (t : ℝ) :
      P.pair (u.shift t) w + P.pair (z.shift (-t)) w = P.pair u w + P.pair z w := by
    simp only [P, FiltrationPairing.atScales_shift_left]
    ring
  have mQ (u z : X) (t : ℝ) :
      Q.pair (u.shift t) w + Q.pair (z.shift (-t)) w = Q.pair u w + Q.pair z w := by
    simp only [Q, FiltrationPairing.atScales_shift_left]
    ring
  constructor
  · intro eq u z a b hu hz
    obtain ⟨c,d,hc,hd,_⟩ := exchange (T := 0) (G := 0) inferInstance hu hz
    have at_point {p : X} {e : ℝ} (h : HeightLE p e) :=
      eq p (subset_closure (show p ∈ {z : X | ∃ c, HeightLE z c} from ⟨e,h⟩))
    rw [submodularGap,submodularGap,at_point hu,at_point hz,at_point hd,at_point hc]
  intro gaps u hu
  exact le_antisymm
    (pair_order mP mQ (fun i j a b hi hj => (gaps i j a b hi hj).le) hu hw)
    (pair_order mQ mP (fun i j a b hi hj => (gaps i j a b hi hj).ge) hu hw)

end HeightGeometry
