import Height

/-!
# Height at a variable scale

Keep the mesh of the integral approximations fixed at 1/k!.
Choose a separate scale q for the lattice displacement. The
height of a normalized filtration must then be divided by q.
The original closed set of height bounds occurs for q = k!.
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

/-- The first factor measures the mesh of the filtration. Only
the second factor measures the size of the lattice move. -/
def cost (X : FiltrationCone F) (q : ℕ → ℝ≥0) (w : ℕ → X.M.Filtration) (k : ℕ) :=
  X.height (w k) / (k.factorial * (q k : ℝ))

/-- Upper bounds before closure, with the same approximations at every scale. -/
def witnesses (X : FiltrationCone F) (q : ℕ → ℝ≥0) : Set (X × ℝ) :=
  {z | ∃ R w, IsDefinableApproximation R z.1 w ∧
    ∀ᶠ k in hyperfilter ℕ, cost X q w k ≤ z.2}

/-- Closed upper bounds on height. The fibre can be empty. -/
def At (q : ℕ → ℝ≥0) (x : X) (a : ℝ) : Prop :=
  (x,a) ∈ closure (witnesses X q)

theorem factorial (x : X) (a : ℝ) :
    At (fun k : ℕ => k.factorial) x a ↔ HeightLE x a := by
  simp [At, witnesses, cost, height_iff_closure, heightWitnesses, sq]

theorem of_mem (h : (x,a) ∈ witnesses X q) : At q x a := subset_closure h

theorem closed (q : ℕ → ℝ≥0) (X : FiltrationCone F) :
    IsClosed {z : X × ℝ | At q z.1 z.2} := isClosed_closure

theorem At.mono (h : At q x a) (le : a ≤ b) : At q x b := by
  let f (z : X × ℝ) := (z.1,z.2 + (b-a))
  have m : f '' witnesses X q ⊆ witnesses X q := by
    rintro _ ⟨p,⟨R,w,hw,low⟩,rfl⟩
    exact ⟨R,w,hw,low.mono fun k hk => hk.trans (le_add_of_nonneg_right (sub_nonneg.mpr le))⟩
  have ne : (x,b) ∈ f '' closure (witnesses X q) := ⟨(x,a),h,by simp [f]⟩
  exact closure_mono m (image_closure_subset_closure_image (by unfold f; fun_prop) ne)

theorem of_larger (h : ∀ b > a, At q x b) : At q x a := by
  have closed' : IsClosed {c | At q x c} :=
    (closed q X).preimage (continuous_const.prodMk continuous_id)
  exact closed'.closure_subset (show a ∈ closure {c | At q x c} from
    closure_mono (show Set.Ioi a ⊆ {c | At q x c} from fun c hc => h c hc)
      (by simp))

variable {R : ℕ} {w : ℕ → X.M.Filtration}

include hq large in
theorem lower (hw : IsDefinableApproximation R x w) {c : ℝ} (hc : c < 0) :
    ∀ᶠ k in hyperfilter ℕ, c ≤ cost X q w k := by
  obtain ⟨C,bound⟩ := X.exists_height_truncate_le
  have small := (NNReal.tendsto_coe_atTop.mpr large).const_div_atTop (-C * R)
  filter_upwards [small.eventually_const_lt hc] with k hk
  have lb := bound (hw.hasIntegerJumps k) 0
  rw [Nat.cast_zero, RealFiltration.truncate_zero,AdelicModel.height_zero,
    Nat.cast_zero, add_zero, Nat.cast_mul] at lb
  have hn : 0 < (k.factorial : ℝ) := by positivity
  have ht := NNReal.coe_pos.mpr (hq k)
  rw [lt_div_iff₀ ht] at hk
  rw [cost,le_div_iff₀ (mul_pos hn ht)]
  linarith [mul_lt_mul_of_pos_left hk hn]

include hq large in
theorem nonneg (h : At q x a) : 0 ≤ a := by
  have sub : witnesses X q ⊆ {p | 0 ≤ p.2} := by
    rintro ⟨u,c⟩ ⟨R,w,hw,low⟩
    change 0 ≤ c
    by_contra! bad
    obtain ⟨b,hb,neg⟩ := exists_between bad
    obtain ⟨k,ge,le⟩ := ((lower hq large hw neg).and low).exists
    exact hb.not_ge (ge.trans le)
  exact closure_minimal sub (isClosed_le continuous_const continuous_snd) h

include hq in
/-- A finite limit of the ratio q/p transfers a bound at q to
a bound at p. For ratio zero, every finite bound becomes zero. -/
theorem change (hp : ∀ k, 0 < p k) {c : ℝ}
    (ratio : Tendsto (fun k => (q k : ℝ) / p k) (hyperfilter ℕ) (𝓝 c))
    (h : At q x a) : At p x (c*a) := by
  let f (z : X × ℝ) := (z.1,c*z.2)
  have m : f '' witnesses X q ⊆ closure (witnesses X p) := by
    rintro _ ⟨⟨u,b⟩,⟨R,w,hw,low⟩,rfl⟩
    refine of_larger (q := p) (x := u) (a := c*b) fun t lt => of_mem ⟨R,w,hw,?_⟩
    filter_upwards [low,(ratio.mul_const b).eventually_lt_const lt] with k hk hl
    have hq' := NNReal.coe_pos.mpr (hq k)
    have hp' := NNReal.coe_pos.mpr (hp k)
    have eq : cost X p w k = ((q k : ℝ) / p k) * cost X q w k := by
      unfold cost
      field_simp
    rw [eq]
    exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans hl.le
  exact closure_minimal m isClosed_closure (image_closure_subset_closure_image
    (show Continuous f by unfold f; fun_prop) ⟨(x,a),h,rfl⟩)


/-- Real jumps may replace integral jumps. Round each normalized
input on the original mesh without increasing its height. -/
theorem of_real {Y : ℕ → X.M.Filtration} {r : ℝ}
    (rep : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • Y k) x)
    (fin : ∀ k, (Y k).IsFinite) (bd : ∀ k, (Y k).IsBounded (k.factorial * r))
    (steps : ∀ k, (Y k).StepsIn {U | IsDefinableFrom X.steps U})
    (low : ∀ᶠ k in hyperfilter ℕ, cost X q Y k ≤ a) :
    (x,a) ∈ witnesses X q := by
  have approx (k : ℕ) : ∃ z : X.M.Filtration, z.HasIntegerJumps (k.factorial * ⌈r⌉₊) ∧
      z.StepsIn {U | IsDefinableFrom X.steps U} ∧ X.height z ≤ X.height (Y k) ∧
      dist (Y k) z ≤ 1 := by
    have b : (Y k).IsBounded (k.factorial * ⌈r⌉₊ : ℕ) :=
      (bd k).mono (by simp [Nat.le_ceil, Nat.factorial_pos])
    simpa [AdelicModel.height] using
      (fin k).exists_hasIntegerJumps_lovasz_le b (steps k) (X.boxDeg 0)
  choose g jumps defsteps le near using approx
  have lim : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • g k) x :=
    rep.inv_smul_of_dist_smul_le tendsto_factorial_hyperfilter
      (.of_forall fun k => by simpa [NeZero.ne] using near k)
  refine ⟨⌈r⌉₊,g,⟨⟨jumps,lim⟩,defsteps⟩,?_⟩
  filter_upwards [low] with k hk
  exact (div_le_div_of_nonneg_right (le k)
    (mul_nonneg (Nat.cast_nonneg k.factorial) (q k).coe_nonneg)).trans hk

theorem At.smul (h : At q x a) (s : ℝ≥0) : At q (s • x) (s*a) := by
  let f (z : X × ℝ) := (s • z.1,s*z.2)
  have m : f '' witnesses X q ⊆ witnesses X q := by
    rintro _ ⟨⟨u,b⟩,⟨N,g,hg,low⟩,rfl⟩
    have rep : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • s • g k) (s • u) := by
      simpa only [smul_comm s] using hg.represents.smul s
    have bd (k : ℕ) : (s • g k).IsBounded (k.factorial * (s * N : ℝ)) :=
      ((hg.hasIntegerJumps k).isBounded.smul s).mono (by push_cast; exact le_of_eq (by ring))
    refine of_real rep (fun k => (hg.hasIntegerJumps k).isFinite.smul s) bd
      (fun k => (hg.stepsIn k).smul .top .bot s) ?_
    filter_upwards [low] with k hk
    rw [cost, X.height_smul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hk s.coe_nonneg
  exact closure_mono m (image_closure_subset_closure_image
    (show Continuous f by unfold f; fun_prop) ⟨(x,a),h,rfl⟩)

include hq large in
theorem At.shift (h : At q x a) (t : ℝ) : At q (x.shift t) a := by
  let f (z : X × ℝ) := (z.1.shift t,z.2)
  have sub : f '' witnesses X q ⊆ closure (witnesses X q) := by
    rintro _ ⟨⟨u,b⟩,⟨N,g,hg,low⟩,rfl⟩
    let z (k : ℕ) := (g k).shift (k.factorial * t)
    have rep : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • z k) (u.shift t) := by
      simpa [z,smul_shift,NeZero.ne] using hg.represents.shift t
    have bd (k : ℕ) : (z k).IsBounded (k.factorial * (N + |t|)) := by
      have e := (hg.hasIntegerJumps k).isBounded
      have le := mul_le_mul_of_nonneg_left (le_abs_self t) (Nat.cast_nonneg k.factorial (α := ℝ))
      have ge := mul_le_mul_of_nonneg_left (neg_le_abs t) (Nat.cast_nonneg k.factorial (α := ℝ))
      refine ⟨const_le_iff.mpr ?_,le_const_iff.mpr fun s hs => ?_⟩
      · apply e.top
        push_cast
        linarith
      apply e.bot
      push_cast
      linarith
    let D := -t * (X.boxDeg 0 (⊤ : X.M.Sub Unit) - X.boxDeg 0 (⊥ : X.M.Sub Unit))
    have err := (NNReal.tendsto_coe_atTop.mpr large).const_div_atTop D
    refine of_larger (x := u.shift t) (a := b) (q := q) fun c lt =>
      of_mem (of_real rep (fun k => (hg.hasIntegerJumps k).isFinite.shift _) bd
        (fun k => (hg.stepsIn k).shift _) ?_)
    filter_upwards [low, err.eventually_le_const (sub_pos.mpr lt)] with k hk he
    have eq : cost X q z k = cost X q g k + D / q k := by
      unfold cost z AdelicModel.height D
      rw [lovasz_shift _ ((hg.hasIntegerJumps k).isFinite.integrable_sub _)]
      have pos := NNReal.coe_pos.mpr (hq k)
      have hn := Nat.factorial_ne_zero k
      field_simp
      ring
    change cost X q g k ≤ b at hk
    linarith
  exact closure_minimal sub isClosed_closure
    (image_closure_subset_closure_image
      (show Continuous f by unfold f Ultralimit.shift; fun_prop) ⟨(x,a),h,rfl⟩)

end Rate

end HeightGeometry
