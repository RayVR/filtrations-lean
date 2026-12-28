import LayerHeight

/-!
# Recover the degree on one subspace

The cost of an indicator can be computed before the
formation of the filtration cone. Approximate its subspace
in the rank metric and use the original box degrees.
The proof charges the rank error at each level and selects
one level of small total cost.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset RealFiltration ValuedModule MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Rate

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {q : ℕ → ℝ≥0} {x y : X} {a b : ℝ}
  {w : ℕ → X.M.Filtration} {R : ℕ}

open Multiplicity (represents_indicators)
local notation "U" => (hyperfilter ℕ)
local notation "C(" r ")" => (ofConst U (RealFiltration.const r) : X)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : X)
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) : X)

theorem binary_jumps {L : Type*} [CompleteMetricLattice L] (S : L) :
    (indicator S).HasIntegerJumps 1 := by
  refine ⟨fun t => ?_,const_le_iff.mpr (by norm_num [step_indicator]),le_const_iff.mpr ?_⟩
  · have le : (⌈t⌉:ℝ) ≤ 1 ↔ t ≤ 1 := by exact_mod_cast (Int.ceil_le (a := t) (z := 1))
    simp [step_indicator,le,Int.ceil_le]
  intro t h
  rw [Nat.cast_one] at h
  simp [step_indicator,not_le.mpr h,not_le.mpr (zero_lt_one.trans h)]

private theorem stage_cost (X : FiltrationCone F) (S : X.M.Sub Unit) {m : ℕ} (hm : 0 < m)
    {z : X.M.Filtration} (hz : z.HasIntegerJumps m)
    (steps : z.StepsIn {A | IsDefinableFrom X.steps A})
    {C : ℝ} (cap : ∀ A : X.M.Sub Unit, X.boxDeg 0 A ≤ C)
    {P : ℝ} (hp : 0 ≤ P) :
    ∃ A : X.M.Sub Unit, IsDefinableFrom X.steps A ∧
      m * (-X.boxDeg 0 A + P * dist A S) ≤ X.height z +
      m * (2*C-X.boxDeg 0 (⊤ : X.M.Sub Unit)) +
      P * (relVal z ((m:ℝ≥0) • indicator S) + relVal ((m:ℝ≥0) • indicator S) z) := by
  let w : X.M.Filtration := (m:ℝ≥0) • indicator S
  have hw : w.HasIntegerJumps m := by simpa using (binary_jumps S).natCast_smul m
  let E (j : ℕ) := z.step ((m:ℝ) - j)
  let D (j : ℕ) := w.step ((m:ℝ) - j)
  let f (j : ℕ) := -X.boxDeg 0 (E j) + P * dist (E j) (D j) + C
  have nn (j : ℕ) : 0 ≤ f j := by
    unfold f
    linarith only [cap (E j),mul_nonneg hp (dist_nonneg (x := E j) (y := D j))]
  have sub : ∑ j ∈ range m, f j ≤ ∑ j ∈ range (2*m), f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => nn j)
  have avg : ∃ j ∈ range m, m * f j ≤ ∑ i ∈ range m, f i := by
    obtain ⟨j,hj,le⟩ := exists_min_image (range m) f (nonempty_range_iff.mpr hm.ne')
    exact ⟨j,hj,by simpa using sum_le_sum le⟩
  obtain ⟨j,hj,lo⟩ := avg
  have mj : (j:ℝ) < m := by exact_mod_cast mem_range.mp hj
  have mp : 0 < (m:ℝ) := by positivity
  have same : D j = S := by
    unfold D w
    rw [step_smul (by positivity),step_indicator,NNReal.coe_natCast]
    rw [ite_eq_right (not_le.mpr (div_pos (sub_pos.mpr mj) mp)),
      ite_eq_left ((div_le_one mp).mpr (sub_le_self _ (Nat.cast_nonneg j)))]
  have distance : ∑ i ∈ range (2*m), dist (E i) (D i) = relVal z w + relVal w z := by
    simp only [dist_eq_relVal_add_relVal,sum_add_distrib,hz.relVal_eq_sum (hz.inf hw),
      hw.relVal_eq_sum (hw.inf hz),E,D]
  have total : (∑ i ∈ range (2*m), f i) =
      X.height z + m * (2*C-X.boxDeg 0 (⊤ : X.M.Sub Unit)) +
      P * (relVal z w + relVal w z) := by
    simp only [f,sum_add_distrib,sum_neg_distrib,← Finset.mul_sum,distance,
      sum_const,card_range,nsmul_eq_mul]
    rw [AdelicModel.height,hz.lovasz_eq_sum X.boxDeg_bot]
    push_cast
    unfold E
    ring
  refine ⟨E j,steps _,?_⟩
  have cmp := (lo.trans sub).trans_eq total
  unfold f at cmp
  rw [same] at cmp
  unfold w at cmp
  linarith only [cmp, mul_nonneg mp.le ((by simpa using cap ⊥) : 0 ≤ C)]

private theorem stage_le (X : FiltrationCone F) (S : X.M.Sub Unit) {m : ℕ}
    (hm : 0 < m) {z : X.M.Filtration} (hz : z.HasIntegerJumps m)
    (steps : z.StepsIn {A | IsDefinableFrom X.steps A})
    {C : ℝ} (cap : ∀ A : X.M.Sub Unit, X.boxDeg 0 A ≤ C)
    {P d : ℝ} (hp : 0 ≤ P) (hd : 0 < d) :
    let u := (m:ℝ≥0)⁻¹ • z
    ∃ A : X.M.Sub Unit, IsDefinableFrom X.steps A ∧
      -X.boxDeg 0 A / d + P * dist A S ≤ X.height z / (m*d) +
      (2*C-X.boxDeg 0 (⊤ : X.M.Sub Unit))/d +
      P * (relVal u (indicator S) + relVal (indicator S) u) := by
  intro u
  obtain ⟨A,defA,h⟩ := stage_cost X S hm hz steps cap (mul_nonneg hp hd.le)
  refine ⟨A,defA,?_⟩
  have hne : (m:ℝ≥0) ≠ 0 := by positivity
  have mp : (0:ℝ) < m := by positivity
  have first := RealFiltration.relVal_smul (m:ℝ≥0) u (indicator S)
  have second := RealFiltration.relVal_smul (m:ℝ≥0) (indicator S) u
  have eq : (m:ℝ≥0) • u = z := smul_inv_smul₀ hne _
  rw [eq,NNReal.coe_natCast] at first second
  rw [first,second] at h
  field_simp
  linarith only [h]

private theorem tends_rel {z w : ℕ → X.M.Filtration} {x y : X}
    (rx : Represents z x) (ry : Represents w y) :
    Tendsto (fun k => relVal (z k) (w k)) U (𝓝 (relVal x y)) :=
  rx.tendsto_mean.sub (rx.inf ry).tendsto_mean

variable (hq : ∀ k, 0 < q k) (large : Tendsto q U atTop)
  (S : ℕ → X.M.Sub Unit)

include hq large in
private theorem from_witness {P : ℝ} (hp : 0 ≤ P) (h : (x,a) ∈ witnesses X q)
    (lt : a + P * (relVal (x.truncate 1) pt(S) + relVal pt(S) (x.truncate 1)) < b) :
    ∀ᶠ k in U, ∃ A : X.M.Sub Unit, IsDefinableFrom X.steps A ∧
      -X.boxDeg 0 A / q k + P * dist A (S k) < b := by
  obtain ⟨N,g,hg,low⟩ := h
  obtain ⟨C,cap⟩ : ∃ C, ∀ A : X.M.Sub Unit, X.boxDeg 0 A ≤ C :=
    X.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.mp
  obtain ⟨D,bd⟩ := X.exists_height_truncate_le
  let z (k : ℕ) := (g k).truncate ((k.factorial:ℕ) : ℝ≥0)
  have hz : IsDefinableApproximation 1 (x.truncate 1) z := by simpa [z] using hg.truncate 1
  let E := D * (N+1) + (2*C-X.boxDeg 0 (⊤ : X.M.Sub Unit))
  have price := (NNReal.tendsto_coe_atTop.mpr large).const_div_atTop E
  have right := (tends_rel hz.represents (represents_indicators S)).add
    (tends_rel (represents_indicators S) hz.represents)
  have total := (price.const_add a).add (right.const_mul P)
  rw [add_zero] at total
  filter_upwards [low,total.eventually_lt_const lt] with k hk small
  have mp : 0 < (k.factorial:ℝ) := by positivity
  have qp := NNReal.coe_pos.mpr (hq k)
  have compare : X.height (z k) / (k.factorial * (q k:ℝ)) ≤ a + D * (N+1) / q k := by
    have le := bd (hg.hasIntegerJumps k) k.factorial
    push_cast at le
    change X.height (g k) / (k.factorial * (q k:ℝ)) ≤ a at hk
    rw [div_le_iff₀ (mul_pos mp qp)] at hk ⊢
    unfold z
    rw [add_mul, mul_left_comm (D * _ / _) (k.factorial:ℝ) (q k:ℝ),
      div_mul_cancel₀ _ qp.ne']
    linarith only [hk,le]
  obtain ⟨A,defA,ok⟩ := stage_le X (S k) k.factorial_pos
    (by simpa using hz.hasIntegerJumps k) (hz.stepsIn k) cap hp qp
  refine ⟨A,defA,ok.trans_lt ?_⟩
  unfold E at small
  rw [add_div] at small
  linarith only [compare,small]

include hq large in
theorem approximate_binary (h : At q pt(S) a) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ k in U, ∃ A : X.M.Sub Unit, IsDefinableFrom X.steps A ∧
      -X.boxDeg 0 A / q k ≤ a+ε ∧ dist A (S k) ≤ ε := by
  have nn := nonneg hq large h
  let P := (a+ε+1) / ε
  have pp : 0 < P := by unfold P; positivity
  let v := pt(S)
  let f (p : X × ℝ) := p.2 + P * (relVal (p.1.truncate 1) v + relVal v (p.1.truncate 1))
  have cont : Continuous f := by
    change Continuous (fun p : X × ℝ => p.2 + P * (((p.1.truncate 1).mean -
      ((p.1.truncate 1) ⊓ v).mean) + (v.mean - (v ⊓ p.1.truncate 1).mean)))
    unfold Ultralimit.mean Ultralimit.truncate
    fun_prop
  have fixed : v.truncate 1 = v := by
    apply ((represents_indicators S).truncate _).unique (represents_indicators S)
    intro k
    have bd : (indicator (S k)).IsBounded (1:ℝ≥0) := by
      simpa using (binary_jumps (S k)).isBounded
    rw [RealFiltration.truncate,inf_eq_left.mpr bd.2,sup_eq_left.mpr bd.1]
  have small : f (v,a) < a+ε := by simpa [f,fixed,relVal] using pos
  obtain ⟨⟨y,c⟩,hw,lt⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    ((cont.tendsto (v,a)).eventually_lt_const small)).exists
  obtain ⟨C,cap⟩ : ∃ C, ∀ A : X.M.Sub Unit, X.boxDeg 0 A ≤ C :=
    X.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.mp
  have little := (NNReal.tendsto_coe_atTop.mpr large).const_div_atTop C
  filter_upwards [from_witness hq large S pp.le (x := y) (a := c) hw (b := a+ε) lt,
    little.eventually_lt_const zero_lt_one] with k good tiny
  obtain ⟨A,defA,low⟩ := good
  refine ⟨A,defA,?_,?_⟩
  · exact (le_add_of_nonneg_right (mul_nonneg pp.le dist_nonneg)).trans low.le
  have floor := (div_le_div_of_nonneg_right (cap A) (q k).coe_nonneg).trans tiny.le
  apply le_of_mul_le_mul_left _ pp
  rw [show P * ε = a+ε+1 from div_mul_cancel₀ _ pos.ne']
  rw [neg_div] at low
  linarith only [floor,low]

private theorem binary_closed (X : FiltrationCone F) (q : ℕ → ℝ≥0) :
    IsClosed {p : X × ℝ | ∃ (A : ℕ → X.M.Sub Unit) (c : ℕ → ℝ),
      Represents (fun k => indicator (A k)) p.1 ∧ Tendsto c U (𝓝 p.2) ∧
      ∀ k, IsDefinableFrom X.steps (A k) ∧ -X.boxDeg 0 (A k) / q k ≤ c k} := by
  have c := isClosed_setOf_exists_represents Nat.hyperfilter_le_atTop
    (S := fun (k : ℕ) (z : X.M.Filtration) (d : ℝ) =>
      ∃ A, IsDefinableFrom X.steps A ∧ z = indicator A ∧ -X.boxDeg 0 A / q k ≤ d)
  refine Eq.mp (congrArg IsClosed ?_) c
  ext ⟨x,a⟩
  constructor
  · rintro ⟨u,b,hu,hb,good⟩
    choose A defA eq costA using good
    exact ⟨A,b,(funext eq : u = _) ▸ hu,hb,fun k => ⟨defA k,costA k⟩⟩
  rintro ⟨A,b,rep,hb,ok⟩
  exact ⟨_,b,rep,hb,fun k => ⟨A k,(ok k).1,rfl,(ok k).2⟩⟩

include hq large in
theorem binary_degree (a : ℝ) :
    At q pt(S) a ↔ ∃ (A : ℕ → X.M.Sub Unit) (c : ℕ → ℝ),
      Tendsto (fun k => dist (A k) (S k)) U (𝓝 0) ∧ Tendsto c U (𝓝 a) ∧
      ∀ k, IsDefinableFrom X.steps (A k) ∧ -X.boxDeg 0 (A k) / q k ≤ c k := by
  have metric (A : ℕ → X.M.Sub Unit) :
      Tendsto (fun k => dist (A k) (S k)) U (𝓝 0) ↔
        Represents (fun k => indicator (A k)) pt(S) := by
    constructor
    · intro d
      have near : dist pt(A) pt(S) = 0 :=
        tendsto_nhds_unique ((represents_indicators A).tendsto_dist (represents_indicators S))
          (by simpa only [dist_indicator_indicator,Real.sqrt_zero] using d.sqrt)
      rw [← dist_eq_zero.mp near]
      exact represents_indicators A
    intro r
    simpa only [dist_indicator_indicator,Real.sq_sqrt (dist_nonneg),dist_self,
      zero_pow (by decide : (2:ℕ) ≠ 0)] using (r.tendsto_dist (represents_indicators S)).pow 2
  constructor
  · intro h
    have raw : (pt(S),a) ∈ {p : X × ℝ | ∃ (A : ℕ → X.M.Sub Unit) (c : ℕ → ℝ),
        Represents (fun k => indicator (A k)) p.1 ∧ Tendsto c U (𝓝 p.2) ∧
        ∀ k, IsDefinableFrom X.steps (A k) ∧ -X.boxDeg 0 (A k) / q k ≤ c k} := by
      apply (binary_closed X q).closure_subset
      refine Metric.mem_closure_iff.mpr fun ε pos => ?_
      let δ := min (ε/2) ((ε/2)^2)
      have dp : 0 < δ := by unfold δ; positivity
      have prod := approximate_binary hq large S h dp
      have ex (k : ℕ) : ∃ A : X.M.Sub Unit, IsDefinableFrom X.steps A ∧
          -X.boxDeg 0 A / q k ≤ a+δ ∧
          ((∃ B, IsDefinableFrom X.steps B ∧ -X.boxDeg 0 B / q k ≤ a+δ ∧ dist B (S k) ≤ δ) →
            dist A (S k) ≤ δ) := by
        by_cases ok : ∃ B, IsDefinableFrom X.steps B ∧ -X.boxDeg 0 B / q k ≤ a+δ ∧ dist B (S k) ≤ δ
        · obtain ⟨B,d,c,l⟩ := ok
          exact ⟨B,d,c,fun _ => l⟩
        exact ⟨⊥,.bot,by simpa using add_nonneg (nonneg hq large h) dp.le,fun p => (ok p).elim⟩
      choose A d price near using ex
      refine ⟨(pt(A),a+δ),⟨A,(fun _ => a+δ),represents_indicators A,tendsto_const_nhds,
        fun k => ⟨d k,price k⟩⟩,?_⟩
      rw [Prod.dist_eq]
      apply max_lt
      · change dist pt(S) pt(A) < ε
        rw [dist_comm]
        refine lt_of_le_of_lt (b := ε/2) ?_ (half_lt_self pos)
        apply le_of_tendsto ((represents_indicators A).tendsto_dist (represents_indicators S))
        filter_upwards [prod] with k hk
        rw [dist_indicator_indicator]
        exact Real.sqrt_le_iff.mpr ⟨by positivity,(near k hk).trans (min_le_right _ _)⟩
      change dist a (a+δ) < ε
      have lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self pos)
      simpa [Real.dist_eq,abs_of_pos dp] using lt
    obtain ⟨A,c,rep,lim,ok⟩ := raw
    exact ⟨A,c,(metric A).mpr rep,lim,ok⟩
  rintro ⟨A,c,d,lim,ok⟩
  let w (k : ℕ) := (k.factorial:ℝ≥0) • indicator (A k)
  have rep : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • w k) pt(S) := by
    simpa [w,NeZero.ne] using (metric A).mp d
  have approx : IsDefinableApproximation 1 pt(S) w := by
    refine ⟨⟨fun k => (binary_jumps _).natCast_smul _,rep⟩,?_⟩
    intro k
    unfold w
    refine StepsIn.smul (𝒟 := {A | IsDefinableFrom X.steps A}) ?_
      IsDefinableFrom.top IsDefinableFrom.bot _
    intro t
    rw [step_indicator]
    split_ifs
    · exact IsDefinableFrom.top
    · exact (ok k).1
    exact IsDefinableFrom.bot
  refine of_larger fun b lb => of_mem ⟨1,w,approx,?_⟩
  filter_upwards [lim.eventually_le_const lb] with k hk
  refine le_trans ?_ ((ok k).2.trans hk)
  unfold cost w
  rw [X.height_smul,AdelicModel.height,lovasz_indicator,
    X.boxDeg_bot,sub_zero,NNReal.coe_natCast,mul_div_mul_left _ _ (by positivity)]

end HeightGeometry.Rate
