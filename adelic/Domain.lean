import Height

/-!
# The closure of the finite-height locus

The large-slope limit of the Lipschitz envelopes detects this closed
set. On it the local pairing at a fixed place recovers distances.
-/

noncomputable section

open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {x y : X} {a b : ℝ}

open Metric

private theorem finite_nonempty (X : FiltrationCone F) :
    {u : X | ∃ b, HeightLE u b}.Nonempty := ⟨0,0,heightLE_zero⟩

/-- The distance from the finite-height locus gives a lower bound at
every slope. -/
theorem envelope_floor (x : X) (Λ : ℝ≥0) :
    (Λ : ℝ) * infDist x {u : X | ∃ b, HeightLE u b} ≤ lipschitzHeight Λ x := by
  unfold lipschitzHeight
  refine le_ciInf fun q => ?_
  have hf : HeightLE (X := X) q.1.1 q.1.2 :=
    height_iff_closure.mpr (subset_closure q.2)
  have lb := infDist_le_dist_of_mem (x := x) (s := {u : X | ∃ b, HeightLE u b})
    (show q.1.1 ∈ _ from ⟨_,hf⟩)
  rw [dist_comm] at lb
  simpa only [Pi.zero_apply, sub_zero, zero_add] using
    add_le_add (nonneg_of_mem_heightWitnesses q.2) (mul_le_mul_of_nonneg_left lb Λ.coe_nonneg)

/-- The recession slope is exactly the distance from the finite-height
locus. Thus the sublinear regime has an intrinsic metric definition. -/
theorem recession (x : X) :
    Tendsto (fun Λ : ℝ≥0 => lipschitzHeight Λ x / (Λ : ℝ)) atTop
      (𝓝 (infDist x {u : X | ∃ b, HeightLE u b})) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with Λ hΛ
    rw [lt_div_iff₀ (NNReal.coe_pos.mpr hΛ),mul_comm]
    exact (mul_lt_mul_of_pos_left hc (NNReal.coe_pos.mpr hΛ)).trans_le (envelope_floor x Λ)
  obtain ⟨u,⟨b,hb⟩,near⟩ := (infDist_lt_iff (finite_nonempty X)).mp hc
  have lim := (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_div_atTop b
  filter_upwards [lim.eventually_lt_const (sub_pos.mpr near),
    eventually_gt_atTop (0 : ℝ≥0)] with Λ small hΛ
  rw [id_eq] at small
  rw [div_lt_iff₀ (NNReal.coe_pos.mpr hΛ)] at small ⊢
  have h := lipschitzHeight_le_add_dist (Λ := Λ) (x := x) (y := u) (T := 0)
  linarith [hb Λ]

/-- Sublinear growth of the height envelopes characterizes the closure
of the finite-height locus. -/
theorem sublinear_iff (x : X) :
    Tendsto (fun Λ : ℝ≥0 => lipschitzHeight Λ x / (Λ : ℝ)) atTop (𝓝 0) ↔
    x ∈ closure {u : X | ∃ b, HeightLE u b} := by
  rw [mem_closure_iff_infDist_zero (finite_nonempty X)]
  exact ⟨tendsto_nhds_unique (recession x),fun h => h ▸ recession x⟩

/-- The allowed errors in the approximate height bounds have an exact
threshold. The statement about the infimum includes the open endpoint. -/
theorem threshold (x : X) :
    IsGLB {r : ℝ | ∃ D, NearHeightLE r x D} (infDist x {u : X | ∃ b, HeightLE u b}) := by
  constructor
  · rintro r ⟨D,hD⟩
    have lim := (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_div_atTop D
    have up := lim.add_const r
    rw [zero_add] at up
    apply le_of_tendsto_of_tendsto (recession x) up
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with Λ hΛ
    rw [id_eq, div_le_iff₀ (NNReal.coe_pos.mpr hΛ), add_mul,
      div_mul_cancel₀ _ (NNReal.coe_pos.mpr hΛ).ne', mul_comm r]
    exact hD Λ
  intro c hc
  apply (le_infDist (finite_nonempty X)).mpr
  rintro u ⟨b,hb⟩
  refine hc ⟨b,fun Λ => ?_⟩
  have h := lipschitzHeight_le_add_dist (Λ := Λ) (x := x) (y := u) (T := 0)
  linarith [hb Λ]

/-- A point in a nontrivial fibre can have strictly positive recession
slope while its local representative has height zero. -/
theorem linear_growth (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ x y : X, HeightLE x 0 ∧ (∀ u, v.pairing.pair y u = v.pairing.pair x u) ∧
      0 < ‖y‖ ∧ (∀ Λ : ℝ≥0, Λ * ‖y‖ / 2 ≤ lipschitzHeight Λ y) ∧
      ∀ r D, NearHeightLE r y D → ‖y‖ ≤ 2 * r := by
  obtain ⟨x,y,hx,_,he,_,hp,sep⟩ := separated X v
  have h : ‖y‖ / 2 ≤ infDist y {u : X | ∃ b, HeightLE u b} := by
    apply (le_infDist (finite_nonempty X)).mpr
    rintro u ⟨b,hb⟩
    linarith [sep u b hb]
  refine ⟨x,y,hx,he,hp,fun Λ => ?_,fun r D hr => ?_⟩
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h Λ.coe_nonneg).trans (envelope_floor ..)
  linarith [h.trans ((threshold y).1 ⟨D,hr⟩)]

/-! ## A local description of the distance -/

/-- The full reconstruction theorem extends to the closure in both
variables, with no uniform height bound on the approximations. -/
theorem recover_closure {ι : Type*} {l : Filter ι} (v : ι → HeightOneSpectrum (𝓞 F))
    (r : ι → ℝ≥0) (escape : Tendsto (fun i => (v i).normalizedLogNorm * r i) l atTop)
    (hy : y ∈ closure {u : X | ∃ c, HeightLE u c})
    (hx : x ∈ closure {u : X | ∃ c, HeightLE u c}) :
    Tendsto (fun i => (v i).pairing.pair y (r i • x) / (r i : ℝ)) l (𝓝 ⟪y,x⟫) := by
  have pos : ∀ᶠ i in l, 0 < (r i : ℝ) := by
    filter_upwards [escape.eventually (eventually_gt_atTop 0)] with i h
    exact pos_of_mul_pos_right h (v i).normalizedLogNorm_pos.le
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · filter_upwards [pos] with i hi
    rw [lt_div_iff₀ hi,mul_comm]
    refine lt_of_lt_of_le ?_ ((v i).pairing.inner_le_pairing ..)
    rw [CatZeroCone.inner_smul_right]
    exact mul_lt_mul_of_pos_left hc hi
  let S := {u : X | ∃ c, HeightLE u c}
  let E (p : X × X) := ‖x‖ * dist y p.1 + ‖p.1‖ * dist x p.2
  have near : (y,x) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hy,hx⟩
  have cont : Continuous (fun p : X × X => ⟪p.1,p.2⟫ + E p) := by unfold E; fun_prop
  have small : ∀ᶠ p : X × X in 𝓝 (y,x), ⟪p.1,p.2⟫ + E p < c :=
    (cont.tendsto (y,x)).eventually_lt_const (by simpa [E] using hc)
  obtain ⟨⟨u,w⟩,⟨⟨b,hu⟩,⟨a,hw⟩⟩,lt⟩ := ((mem_closure_iff_frequently.mp near).and_eventually
    small).exists
  have bound := (recover_along v r escape hu hw).add_const (E (u,w))
  filter_upwards [pos,bound.eventually_lt_const lt] with i hi h
  apply lt_of_le_of_lt _ h
  have abs := (le_abs_self _).trans ((v i).pairing.abs_pair_sub_le y u (r i • x) (r i • w))
  rw [CatZeroCone.norm_smul, dist_smul_smul,one_mul,one_mul] at abs
  dsimp only [E]
  rw [div_le_iff₀ hi, add_mul, div_mul_cancel₀ _ hi.ne']
  linarith

/-- The Lipschitz norm of the difference of two local rows is exactly
the distance between their points on the closed domain. -/
theorem row_metric (v : HeightOneSpectrum (𝓞 F))
    (hx : x ∈ closure {u : X | ∃ c, HeightLE u c})
    (hy : y ∈ closure {u : X | ∃ c, HeightLE u c}) (C : ℝ≥0) :
    dist x y ≤ (C : ℝ) ↔ LipschitzWith C
      (fun u : X => v.pairing.pair x u - v.pairing.pair y u) := by
  constructor
  · intro h
    refine LipschitzWith.of_le_add_mul C fun u w => ?_
    have sub := v.pairing.sub_sub_le x y u w
    rw [one_mul] at sub
    exact sub_le_iff_le_add'.mp (sub.trans (mul_le_mul_of_nonneg_right h dist_nonneg))
  intro h
  have escape : Tendsto (fun r : ℝ≥0 => v.normalizedLogNorm * (r : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos v.normalizedLogNorm_pos).mpr
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have lim {u w : X} (hu : u ∈ closure {a : X | ∃ b, HeightLE a b})
      (hw : w ∈ closure {a : X | ∃ b, HeightLE a b}) :=
    recover_closure (fun _ => v) id escape hu hw
  have four := ((lim hx hx).sub (lim hy hx)).sub ((lim hx hy).sub (lim hy hy))
  have dl : dist x y ^ 2 ≤ C * dist x y := by
    rw [CatZeroCone.inner_self, CatZeroCone.inner_self, CatZeroCone.inner_comm y x] at four
    rw [dist_sq_eq, show ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x,y⟫ =
      ‖x‖ ^ 2 - ⟪x,y⟫ - (⟪x,y⟫ - ‖y‖ ^ 2) by ring]
    apply le_of_tendsto four
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with r hr
    simp only [id_eq, ← sub_div]
    rw [div_le_iff₀ (NNReal.coe_pos.mpr hr)]
    have hh := h.le_add_mul (r • x) (r • y)
    rw [dist_smul_smul] at hh
    linarith
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with he | hp
  · exact he.ge.trans C.coe_nonneg
  rw [sq] at dl
  exact le_of_mul_le_mul_right dl hp

end HeightGeometry
