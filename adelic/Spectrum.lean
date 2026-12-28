import Depth
import Scales
import Domain

/-!
# How much contact survives a change of scale?

The integer samples of any local response give a distribution of
depths. Its mass at infinity measures the part that can survive at
scales larger than every fixed multiple of the original scale.
-/

noncomputable section

open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {x y : X} {a b : ℝ}

open scoped fwdDiff

section Profile

variable {Y : Type*} [CatZeroCone Y] (B : BusemannPairing Y 1) (u w : Y)

/-- Excess over the global inner product, sampled at unit intervals. -/
def profile (n : ℕ) : ℝ := B.excess u ((n : ℝ≥0) • w)

theorem profile_zero : profile B u w 0 = 0 := by
  simp [profile, BusemannPairing.excess, BusemannPairing.zero_right]

/-- Contact can only increase with depth. This part holds for
every Busemann pairing of weight one. -/
theorem profile_monotone : Monotone (profile B u w) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have exact' : B.pair w ((n : ℝ≥0) • w) ≤ ⟪w,(n : ℝ≥0) • w⟫ := by
    have h := (le_abs_self _).trans (B.abs_pair_le w ((n : ℝ≥0) • w))
    rw [CatZeroCone.inner_smul_right,CatZeroCone.inner_self]
    rw [one_mul,CatZeroCone.norm_smul, mul_assoc, ← sq] at h
    exact h
  have add : (n : ℝ≥0) • w ∔ w = ((n + 1 : ℕ) : ℝ≥0) • w := by
    simpa using smul_coneAdd_smul (n : ℝ≥0) 1 w
  have h := B.le_pairing_coneAdd_right u exact'
  rw [add] at h
  simp only [profile,BusemannPairing.excess,one_mul,CatZeroCone.inner_smul_right,
    Nat.cast_succ, NNReal.coe_add, NNReal.coe_one]
  push_cast at *
  linarith

end Profile

section Scales

variable (v : HeightOneSpectrum (𝓞 F)) (y x : X)
  {q : ℕ → ℝ≥0} (hq : ∀ k, 0 < q k)

/-- Real concavity holds along each ray of a local action. -/
theorem ray_concavity {a b : ℝ≥0} (hab : a + b = 1) (s t : ℝ≥0) :
    let B : BusemannPairing X 1 := (X.lattices v).pairing.atScales hq
    a * B.pair y (s • x) + b * B.pair y (t • x) ≤ B.pair y ((a * s + b * t) • x) := by
  have lim (r : ℝ≥0) := (X.lattices v).pairing.tendsto_atScales hq y.represents_out
    (x.represents_out.smul r)
  refine le_of_tendsto_of_tendsto' (((lim s).const_mul _).add ((lim t).const_mul _))
    (lim _) fun k => ?_
  let P := (X.lattices v).pairing (ι := Unit)
  have h : (a : ℝ) * P.pair (y.out k) (s • q k • x.out k) +
      b * P.pair (y.out k) (t • q k • x.out k) ≤ P.pair (y.out k) ((a*s+b*t) • q k • x.out k) :=
    tower_concave _ _ _ _ hab s t
  rw [smul_comm s,smul_comm t,smul_comm (a*s+b*t)] at h
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right h (q k).coe_nonneg

/-- The marginal amount of contact decreases with depth. -/
theorem increments_antitone :
    Antitone (fwdDiff 1 (profile ((X.lattices v).pairing.atScales hq) y x)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h := ray_concavity v y x hq (add_halves (1 : ℝ≥0)) n ((n+1+1 : ℕ) : ℝ≥0)
  rw [show (1 : ℝ≥0) / 2 * n + 1 / 2 * ((n+1+1 : ℕ) : ℝ≥0) = ((n+1 : ℕ) : ℝ≥0) by
    push_cast; ring] at h
  simp only [fwdDiff, profile, BusemannPairing.excess, one_mul, CatZeroCone.inner_smul_right]
  push_cast at *
  linarith

/-- The entire contact at depth m splits into the contributions from
finite depths and the part that survives indefinitely. -/
theorem profile_decomposition (m : ℕ) :
    let f := profile ((X.lattices v).pairing.atScales hq) y x
    HasSum (fun i : ℕ => (↑(min (i+1) m) : ℝ) * Depth.mass f i)
      (f m - m * Depth.residual f) :=
  Depth.clipped (profile_zero ..) (profile_monotone ..) (increments_antitone v y x hq) m

end Scales


/-! ## Spectra at the arithmetic scale -/

theorem no_residual (v : HeightOneSpectrum (𝓞 F))
    (hy : y ∈ closure {u : X | ∃ c, HeightLE u c})
    (hx : x ∈ closure {u : X | ∃ c, HeightLE u c}) :
    Depth.residual (profile v.pairing y x) = 0 := by
  have escape : Tendsto (fun n : ℕ => v.normalizedLogNorm * ((n : ℝ≥0) : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos v.normalizedLogNorm_pos).mpr
      (NNReal.tendsto_coe_atTop.mpr tendsto_natCast_atTop_atTop)
  have h := (recover_closure (fun _ => v) (fun n : ℕ => (n : ℝ≥0)) escape hy hx).sub_const ⟪y,x⟫
  rw [sub_self] at h
  refine tendsto_nhds_unique (Depth.average (profile_zero ..) (profile_monotone ..)
    (increments_antitone v y x NNReal.factorial_pos)) (h.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ne : (n : ℝ) ≠ 0 := by positivity
  simp [profile, BusemannPairing.excess, CatZeroCone.inner_smul_right, sub_div, ne]

/-- When the reference point has height zero, the first moments
over all finite places have a common height bound. -/
theorem moment_budget (hy : HeightLE y b) (hx : HeightLE x 0) :
    let M := fun v : HeightOneSpectrum (𝓞 F) => v.normalizedLogNorm *
      ∑' i : ℕ, ((i : ℝ) + 1) * Depth.mass (profile v.pairing y x) i
    Summable M ∧ (∑' v, M v) ≤ b := by
  obtain ⟨bd,hs,hb⟩ := contact_total hy hx
  have eq (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
      v.normalizedLogNorm * profile v.pairing y x n = contact v y x n := by
    simp [profile,contact,BusemannPairing.excess]
  have finite (v : HeightOneSpectrum (𝓞 F)) :
      BddAbove (Set.range (profile v.pairing y x)) := by
    refine ⟨(⨆ d, contact v y x d) / v.normalizedLogNorm, Set.forall_mem_range.mpr fun n => ?_⟩
    rw [le_div_iff₀ v.normalizedLogNorm_pos, mul_comm,eq]
    exact le_ciSup (bd v) _
  have val (v : HeightOneSpectrum (𝓞 F)) :
      v.normalizedLogNorm * (∑' i : ℕ, ((i : ℝ) + 1) * Depth.mass (profile v.pairing y x) i) =
      ⨆ d, contact v y x d := by
    have m := Depth.first_moment (f := profile v.pairing y x) (profile_zero ..) (profile_monotone ..)
      (increments_antitone v y x NNReal.factorial_pos) (finite v)
    rw [m.tsum_eq, Real.mul_iSup_of_nonneg v.normalizedLogNorm_pos.le]
    simp_rw [eq]
    have bounded : BddAbove (Set.range fun n : ℕ => contact v y x n) :=
      (bd v).mono (by rintro _ ⟨n,rfl⟩; exact ⟨n,rfl⟩)
    refine le_antisymm (ciSup_le fun _ => le_ciSup (bd v) _) (ciSup_le fun r => ?_)
    obtain ⟨n,hn⟩ := exists_nat_ge r
    exact (contact_mono v y x hn).trans (le_ciSup bounded n)
  dsimp only
  simp_rw [val]
  exact ⟨hs,hb⟩

/-- Orthogonal points with identical local tests can have no
finite depth mass at all. The entire response survives. -/
theorem pure_residual (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ y z : X, ⟪y,z⟫ = 0 ∧
      (∀ n, profile v.pairing y z n = n * Real.log v.p) ∧
      (∀ n, Depth.mass (profile v.pairing y z) n = 0) ∧
      Depth.residual (profile v.pairing y z) = Real.log v.p := by
  obtain ⟨x,y,z,_,_,_,ny,_,hz,_,py,pz⟩ := two_periods X v
  have eq (n : ℕ) : profile v.pairing y z n = n * Real.log v.p := by
    unfold profile BusemannPairing.excess
    rw [pz n y, ← py n y, self_ray, ny, CatZeroCone.inner_smul_right, hz]
    simp
  have slope (n : ℕ) : Δ_[1] (profile v.pairing y z) n = Real.log v.p := by
    simp only [fwdDiff, eq]
    push_cast
    ring
  exact ⟨y,z,hz,eq,fun n => by simp [Depth.mass,slope],by simp [Depth.residual,slope]⟩


section Faster

variable (v : HeightOneSpectrum (𝓞 F)) (y x : X)
    {q : ℕ → ℝ≥0} (hq : ∀ k, 0 < q k)

/-- The escaping mass is the largest excess at a scale that
dominates every fixed multiple of q. The maximum is attained. -/
theorem largest_faster :
    IsGreatest {c : ℝ | ∃ s : ℕ → ℝ≥0, ∃ hs : ∀ k, 0 < s k,
      (∀ r : ℝ≥0, ∀ᶠ k in hyperfilter ℕ, q k * r ≤ s k) ∧
      ((X.lattices v).pairing.atScales hs).excess y x = c}
      (Depth.residual (profile ((X.lattices v).pairing.atScales hq) y x)) := by
  let P := (X.lattices v).pairing (ι := Unit)
  let f := profile (P.atScales hq) y x
  let p (n k : ℕ) := q k * ((n+1 : ℕ) : ℝ≥0)
  have hp (n k : ℕ) : 0 < p n k := mul_pos (hq k) (by positivity)
  let g (n : ℕ) := (P.atScales (hp n)).excess y x
  have lim : Tendsto g atTop (𝓝 (Depth.residual f)) := by
    have m := Depth.average (f := f) (profile_zero ..) (profile_monotone ..)
      (increments_antitone v y x hq)
    refine (m.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    have hr : 0 < ((n+1 : ℕ) : ℝ≥0) := by positivity
    have h : (P.atScales hq).pair y (((n+1 : ℕ) : ℝ≥0) • x) =
        (((n + 1 : ℕ) : ℝ≥0) : ℝ) * (P.atScales (hp n)).pair y x :=
      fixed_factor v y x hq hr
    simp only [Function.comp_apply, f, profile, g, BusemannPairing.excess,
      one_mul, h, CatZeroCone.inner_smul_right, ← mul_sub, NNReal.coe_natCast]
    rw [mul_div_cancel_left₀ _ (by positivity)]
  constructor
  · let A (n k : ℕ) := P.pair (y.out k) (p n k • x.out k) / (p n k : ℝ) - ⟪y,x⟫
    have hl (n) : Tendsto (A n) (hyperfilter ℕ) (𝓝 (g n)) := by
      simpa only [A,g,BusemannPairing.excess,one_mul] using
        (P.tendsto_atScales (hp n) y.represents_out x.represents_out).sub_const ⟪y,x⟫
    obtain ⟨d,hd,close⟩ := choose_depth
      (fun n k => dist (A n k) (g n) < 1 / ((n : ℝ) + 1))
      (fun n => Metric.tendsto_nhds.mp (hl n) _ Nat.one_div_pos_of_nat)
    let s k := p (d k) k
    have hs (k) : 0 < s k := hp _ _
    refine ⟨s,hs,fun r => ?_,?_⟩
    · have big : Tendsto (fun k => ((d k + 1 : ℕ) : ℝ≥0)) (hyperfilter ℕ) atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hd)
      exact (big.eventually (eventually_ge_atTop r)).mono fun k hk => mul_le_mul' le_rfl hk
    have hlim : Tendsto (fun k => A (d k) k) (hyperfilter ℕ)
        (𝓝 ((P.atScales hs).excess y x)) := by
      simpa only [A,s,BusemannPairing.excess,one_mul] using
        (P.tendsto_atScales hs y.represents_out x.represents_out).sub_const ⟪y,x⟫
    have err : Tendsto (fun k => 1 / ((d k : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
    refine tendsto_nhds_unique hlim (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    filter_upwards [close, err.eventually_lt_const (half_pos hε),
      Metric.tendsto_nhds.mp (lim.comp hd) _ (half_pos hε)] with k hk e t
    exact (dist_triangle (A (d k) k) (g (d k)) (Depth.residual f)).trans_lt
      ((add_lt_add (hk.trans e) t).trans_eq (add_halves _))
  rintro _ ⟨s,hs,faster,rfl⟩
  refine ge_of_tendsto' lim fun n => ?_
  exact sub_le_sub (scales_antitone v y x (hp n) hs (faster _)) le_rfl


/-- Every value between zero and the residual is realized at a
faster scale. The construction only interpolates along a single ray. -/
theorem faster_interval :
    {c : ℝ | ∃ s : ℕ → ℝ≥0, ∃ hs : ∀ k, 0 < s k,
      (∀ r : ℝ≥0, ∀ᶠ k in hyperfilter ℕ, q k * r ≤ s k) ∧
      ((X.lattices v).pairing.atScales hs).excess y x = c} =
    Set.Icc 0 (Depth.residual (profile ((X.lattices v).pairing.atScales hq) y x)) := by
  let P := (X.lattices v).pairing (ι := Unit)
  have top := largest_faster v y x hq
  ext c
  constructor
  · intro h
    refine ⟨?_,top.2 h⟩
    obtain ⟨s,hs,_,rfl⟩ := h
    exact sub_nonneg.mpr ((P.atScales hs).inner_le y x)
  intro hc
  obtain ⟨s,hs,big,hit⟩ := top.1
  obtain ⟨t,ht,more,reach⟩ := adapted_scale X (fun _ => v) (fun _ => y) (fun _ => x)
    (fun _ => s)
  have ge : ∀ᶠ k in hyperfilter ℕ, s k ≤ t k :=
    Nat.hyperfilter_le_atTop (by simpa using more 0 1)
  have zero : (P.atScales ht).excess y x = 0 := by
    simp only [BusemannPairing.excess, one_mul, sub_eq_zero]
    exact reach ht (Eventually.of_forall fun _ => le_rfl) 0
  rcases hc.1.eq_or_lt with rfl | pos
  · exact ⟨t,ht,fun r => ((big r).and ge).mono fun k h => h.1.trans h.2,zero⟩
  rcases hc.2.eq_or_lt with rfl | lt
  · exact ⟨s,hs,big,hit⟩
  let A (k : ℕ) (r : ℝ≥0) := P.pair (y.out k) (r • x.out k) / r - ⟪y,x⟫
  have lim {p : ℕ → ℝ≥0} (hp : ∀ k, 0 < p k) :
      Tendsto (fun k => A k (p k)) (hyperfilter ℕ) (𝓝 ((P.atScales hp).excess y x)) := by
    simpa only [A,BusemannPairing.excess,one_mul] using
      (P.tendsto_atScales hp y.represents_out x.represents_out).sub_const ⟪y,x⟫
  have ls := lim hs
  have lt' := lim ht
  rw [zero] at lt'
  rw [hit] at ls
  have choices : ∀ᶠ k in hyperfilter ℕ, ∃ r : ℝ≥0, s k ≤ r ∧ A k r = c := by
    filter_upwards [ge,ls.eventually_const_lt lt,lt'.eventually_lt_const pos]
      with k hk hi lo
    have right : Continuous (fun z => P.pair (y.out k) z) :=
      (LipschitzWith.of_le_add_mul' ‖y.out k‖ fun u w => by
        simpa only [one_mul, sub_le_iff_le_add', add_comm] using
          P.pair_sub_pair_le_mul_dist_right (y.out k) u w).continuous
    have cont : ContinuousOn (A k) (Set.Icc (s k) (t k)) := by
      apply ContinuousOn.sub _ continuousOn_const
      exact (right.comp (show Continuous (fun r : ℝ≥0 => r • x.out k) by fun_prop)).continuousOn.div
        (by fun_prop) fun r hr => (NNReal.coe_pos.mpr ((hs k).trans_le hr.1)).ne'
    obtain ⟨r,hr,eq⟩ := intermediate_value_Icc' hk cont (show c ∈ _ from ⟨lo.le,hi.le⟩)
    exact ⟨r,hr.1,eq⟩
  classical
  let u (k : ℕ) := if h : ∃ r : ℝ≥0, s k ≤ r ∧ A k r = c then h.choose else s k
  have gu (k : ℕ) : s k ≤ u k := by
    unfold u
    split
    · rename_i h
      exact h.choose_spec.1
    exact le_rfl
  have hu k := (hs k).trans_le (gu k)
  refine ⟨u,hu,fun r => (big r).mono fun k h => h.trans (gu k),?_⟩
  exact tendsto_nhds_unique (lim hu) (tendsto_const_nhds.congr' (choices.mono fun k hk => by
    dsimp only [u]
    rw [dite_eq_left hk]
    exact hk.choose_spec.2.symm))

end Faster

end HeightGeometry
