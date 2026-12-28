import Balance

/-!
# Exchange of height at any divergent scale

Use a common denominator k! q(k) for the local tests and the
global height. The error of exchange is then at most 2R / q(k)
for flags with jumps in [-R,R]. It tends to zero, including when
q(k) is much smaller than k!.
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

/-- The change of lattice at the chosen scale, summed over finitely many primes. -/
def test (z : X) : ℝ :=
  ∑ v ∈ s, v.normalizedLogNorm * ((X.lattices v).pairing.atScales hq).pair z (u v)

theorem test_smul (c : ℝ≥0) (z : X) : test hq s u (c • z) = c * test hq s u z := by
  simp [test,BusemannPairing.smul_left,Finset.mul_sum,mul_left_comm]

theorem test_shift (x y : X) (t : ℝ) :
    test hq s u (x.shift t) + test hq s u (y.shift (-t)) =
      test hq s u x + test hq s u y := by
  unfold test
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [FiltrationPairing.atScales_shift_left]
  ring

theorem continuous_test : Continuous (test hq s u) := by
  unfold test
  exact continuous_finsetSum s fun v _ =>
    continuous_const.mul (((X.lattices v).pairing.atScales hq).continuous_pair (u v))

theorem tendsto_test {R : ℕ} {w : ℕ → X.M.Filtration} (hw : IsDefinableApproximation R x w) :
    Tendsto (fun k => X.lattices.pair s (w k) (fun v => q k • (u v).out k) /
      (k.factorial * (q k : ℝ))) (hyperfilter ℕ) (𝓝 (test hq s u x)) := by
  simp only [test,GlobalLattices.pair, RankModule.Filtration.pow_unit, sum_div, mul_div_assoc]
  refine tendsto_finsetSum s fun v _ => Tendsto.const_mul _ ?_
  simpa only [BusemannPairing.smul_left, NNReal.coe_inv, NNReal.coe_natCast,
    inv_mul_eq_div,div_div] using!
    (X.lattices v).pairing.tendsto_atScales hq hw.represents (u v).represents_out

include large in
private theorem exchange_either_raw (hx : (x,a) ∈ witnesses X q) (hy : (y,b) ∈ witnesses X q)
    (c : ℝ) :
    At q (x ⊓ y) c ∨ At q (x ⊔ y) (a + b - submodularGap (test hq s u) x y - c) := by
  obtain ⟨R₁,w,hw,low⟩ := hx
  obtain ⟨R₂,w',hw',low'⟩ := hy
  obtain ⟨R, le, le'⟩ := exists_ge_ge R₁ R₂
  replace hw := hw.mono le
  replace hw' := hw'.mono le'
  let z := fun k v => q k • (u v).out k
  let gap (k) := submodularGap (X.lattices.pair s · (z k)) (w k) (w' k) /
    (k.factorial * (q k : ℝ))
  have law (k) :
      cost X q (fun i => w i ⊔ w' i) k + cost X q (fun i => w i ⊓ w' i) k + gap k ≤
        cost X q w k + cost X q w' k + 2 * R / q k := by
    simp only [cost,gap, ← add_div]
    grw [X.height_sup_add_height_inf_le (hw.hasIntegerJumps k) (hw'.hasIntegerJumps k)
      (hw.stepsIn k) (hw'.stepsIn k)]
    have pos := hq k
    simp [field]
  have lim : Tendsto gap (hyperfilter ℕ) (𝓝 (submodularGap (test hq s u) x y)) := by
    simpa only [← add_div, ← sub_div] using!
      ((((tendsto_test hq s u hw).add (tendsto_test hq s u hw')).sub
        (tendsto_test hq s u (hw.sup hw'))).sub (tendsto_test hq s u (hw.inf hw')))
  have err := (NNReal.tendsto_coe_atTop.mpr large).const_div_atTop (2 * R : ℝ)
  by_cases m : ∀ᶠ k in hyperfilter ℕ, cost X q (fun i => w i ⊓ w' i) k ≤ c
  · exact .inl (of_mem ⟨R,_,hw.inf hw',m⟩)
  refine .inr (of_larger fun t ht => of_mem ⟨R,_,hw.sup hw',?_⟩)
  have up := (((err.const_add (a+b)).sub lim).sub_const c)
  filter_upwards [low,low',Ultrafilter.eventually_not.mpr m,
    up.eventually_lt_const (show a+b+0-submodularGap (test hq s u) x y-c < t by simpa using ht)]
      with k hwk hwk' hmin hb
  change cost X q w k ≤ a at hwk
  change cost X q w' k ≤ b at hwk'
  linarith [law k]


theorem extend_two {P : (X × ℝ) × (X × ℝ) → Prop} (hx : At q x a) (hy : At q y b)
    (hc : IsClosed {z | P z})
    (raw : ∀ w z : X, ∀ c d, (w,c) ∈ witnesses X q → (z,d) ∈ witnesses X q →
      P ((w,c),(z,d))) : P ((x,a),(y,b)) := by
  have mem : ((x,a),(y,b)) ∈ closure (witnesses X q ×ˢ witnesses X q) := by
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  apply closure_minimal _ hc mem
  rintro ⟨⟨w,e⟩,⟨z,d⟩⟩ ⟨hw,hz⟩
  exact raw w z e d hw hz

include large in
private theorem exchange_either (hx : At q x a) (hy : At q y b) (c : ℝ) :
    At q (x ⊓ y) c ∨ At q (x ⊔ y) (a+b-submodularGap (test hq s u) x y-c) := by
  let D (p : (X × ℝ) × (X × ℝ)) :=
    p.1.2 + p.2.2 - submodularGap (test hq s u) p.1.1 p.2.1
  have cont := continuous_test hq s u
  have cd : Continuous D := by unfold D submodularGap; fun_prop
  let f (p : (X × ℝ) × (X × ℝ)) := (p.1.1 ⊓ p.2.1, c)
  let g (p : (X × ℝ) × (X × ℝ)) := (p.1.1 ⊔ p.2.1, D p - c)
  have ca := (closed q X).preimage (show Continuous f by unfold f; fun_prop)
  have cb := (closed q X).preimage (show Continuous g by unfold g; fun_prop)
  exact extend_two (P := fun p => At q (p.1.1 ⊓ p.2.1) c ∨ At q (p.1.1 ⊔ p.2.1) (D p - c))
    hx hy (ca.union cb) fun _ _ _ _ hw hz => exchange_either_raw hq large s u hw hz c

include large in
/-- The two output heights share the remaining budget. At any proposed
split either the meet can use its share or the join can use its share.
The two closed half-lines must intersect. -/
theorem exchange (hx : At q x a) (hy : At q y b) :
    ∃ c d : ℝ, At q (x ⊓ y) c ∧ At q (x ⊔ y) d ∧
      c + d + submodularGap (test hq s u) x y = a + b := by
  let C := a+b-submodularGap (test hq s u) x y
  have either := exchange_either hq large s u hx hy
  let A := {c | At q (x ⊓ y) c}
  let B := {c | At q (x ⊔ y) (C-c)}
  have ca : IsClosed A := (closed q X).preimage (continuous_const.prodMk continuous_id)
  have cb : IsClosed B := (closed q X).preimage
    (continuous_const.prodMk (continuous_const.sub continuous_id))
  have ha : C + 1 ∈ A := (either (C+1)).resolve_right fun bad => by
    linarith [nonneg hq large bad]
  have hb : -1 ∈ B := (either (-1)).resolve_left fun bad => by
    linarith [nonneg hq large bad]
  obtain ⟨c,_,hc,hd⟩ := isPreconnected_closed_iff.mp isPreconnected_univ A B ca cb
    (fun c _ => either c) ⟨_,Set.mem_univ _,ha⟩ ⟨_,Set.mem_univ _,hb⟩
  refine ⟨c,C-c,hc,hd,?_⟩
  dsimp only [C]
  ring

end Rate

end HeightGeometry
