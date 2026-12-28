import Filtrations.Geometry.Quadrant

/-!
# Four disjoint squares

These four translates of a square will evaluate three terms at the same
threshold, and one term at a lower threshold.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Filtrations.Quadrant

private abbrev plane : Measure (ℝ × ℝ) := volume.prod volume
private def quarter (a b : ℝ) := Ioc a (a + 1/4) ×ˢ Ioc b (b + 1/4)

private theorem measurable_quarter (a b : ℝ) : MeasurableSet (quarter a b) :=
  measurableSet_Ioc.prod measurableSet_Ioc

private theorem quarter_image (a b : ℝ) :
    (fun p : ℝ × ℝ => (a,b) + p) '' quarter 0 0 = quarter a b := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩, ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩, rfl⟩
    change (a < a+x ∧ a+x ≤ a+1/4) ∧ b < b+y ∧ b+y ≤ b+1/4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    refine ⟨(p.1-a, p.2-b), ?_, ?_⟩
    · exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,
        ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
    · ext <;> simp

private theorem quarter_integral (f : ℝ × ℝ → ℝ) (a b : ℝ) :
    (∫ p in quarter a b, f p ∂plane) =
      ∫ p in quarter 0 0, f ((a,b) + p) ∂plane := by
  rw [← quarter_image]
  exact (measurePreserving_add_left plane (a,b)).setIntegral_image_emb
    (Homeomorph.addLeft (a,b)).toMeasurableEquiv.measurableEmbedding f _

private theorem quarter_integrable {f : ℝ × ℝ → ℝ} (hf : Integrable f area)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntegrableOn f (quarter a b) plane ∧
    IntegrableOn (fun p => f ((a,b) + p)) (quarter 0 0) plane := by
  unfold area ray at hf
  rw [Measure.prod_restrict] at hf
  have hq : IntegrableOn f (quarter a b) plane :=
    IntegrableOn.mono_set hf fun _ h => ⟨ha.trans_lt h.1.1, hb.trans_lt h.2.1⟩
  refine ⟨hq, ?_⟩
  have hh := ((measurePreserving_add_left plane (a,b)).integrableOn_comp_preimage
    (Homeomorph.addLeft (a,b)).toMeasurableEquiv.measurableEmbedding).mpr hq
  refine hh.mono_set fun p hp => ?_
  exact (show (a,b) + p ∈ quarter a b from (quarter_image a b) ▸
    (show (a,b) + p ∈ (fun q => (a,b) + q) '' quarter 0 0 from ⟨p, hp, rfl⟩))

private theorem separate {a b c d : ℝ}
    (he : a+1/4 ≤ c ∨ b+1/4 ≤ d ∨ c+1/4 ≤ a ∨ d+1/4 ≤ b) :
    Disjoint (quarter a b) (quarter c d) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ ⟨⟨h5,h6⟩,⟨h7,h8⟩⟩
  rcases he with h | h | h | h <;> linarith

/-- A pointwise lower bound on four translates gives a lower bound on the integral. -/
theorem four_squares {f : ℝ × ℝ → ℝ} (hf : Integrable f area) (hn : ∀ p, 0 ≤ f p)
    {k : ℝ} (hk : ∀ a b : ℝ, 0 < a → a ≤ 1/4 → 0 < b → b ≤ 1/4 →
      k ≤ f (a,b) + f (1/4+a,1/4+b) + f (1/2+a,b) + f (a,1/2+b)) :
    k/16 ≤ ∫ p, f p ∂area := by
  let s := quarter 0 0
  let t := quarter (1/4) (1/4)
  let u := quarter (1/2) 0
  let v := quarter 0 (1/2)
  have is := (quarter_integrable hf (a := 0) (b := 0) le_rfl le_rfl).1
  obtain ⟨it, jt⟩ := quarter_integrable hf (a := 1/4) (b := 1/4) (by norm_num) (by norm_num)
  obtain ⟨iu, ju⟩ := quarter_integrable hf (a := 1/2) (b := 0) (by norm_num) le_rfl
  obtain ⟨iv, jv⟩ := quarter_integrable hf (a := 0) (b := 1/2) le_rfl (by norm_num)
  have hst : Disjoint s t := separate (by norm_num)
  have hstu : Disjoint (s ∪ t) u := disjoint_union_left.mpr
    ⟨separate (by norm_num), separate (by norm_num)⟩
  have hstuv : Disjoint (s ∪ t ∪ u) v := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨separate (by norm_num), separate (by norm_num)⟩,
      separate (by norm_num)⟩
  have hvol : plane s = ENNReal.ofReal (1/4) * ENNReal.ofReal (1/4) := by
    simp [s, quarter, plane, Measure.prod_prod, Real.volume_Ioc]
  have hconst : IntegrableOn (fun _ => k) s plane :=
    integrableOn_const.mpr (Or.inr (by
      rw [hvol]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  calc
    k/16 = ∫ _ in s, k ∂plane := by
      rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      ring
    _ ≤ ∫ p in s, f p + f ((1/4,1/4) + p) + f ((1/2,0) + p) + f ((0,1/2) + p) ∂plane := by
      refine setIntegral_mono_on hconst (((is.add jt).add ju).add jv) (measurable_quarter _ _) ?_
      rintro ⟨a,b⟩ ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩
      simpa using hk a b ha (by simpa using ha') hb (by simpa using hb')
    _ = ∫ p in s ∪ t ∪ u ∪ v, f p ∂plane := by
      erw [integral_add ((is.add jt).add ju) jv, integral_add (is.add jt) ju, integral_add is jt,
        setIntegral_union hstuv (measurable_quarter _ _) ((is.union it).union iu) iv,
        setIntegral_union hstu (measurable_quarter _ _) (is.union it) iu,
        setIntegral_union hst (measurable_quarter _ _) is it,
        quarter_integral f (1/4) (1/4), quarter_integral f (1/2) 0, quarter_integral f 0 (1/2)]
    _ ≤ _ := by
      unfold area ray at hf ⊢
      rw [Measure.prod_restrict] at hf ⊢
      apply setIntegral_mono_set hf (Eventually.of_forall hn)
      apply Eventually.of_forall
      rintro p (((hp | hp) | hp) | hp) <;> exact
        ⟨lt_of_le_of_lt (by norm_num) hp.1.1, lt_of_le_of_lt (by norm_num) hp.2.1⟩

end Filtrations.Quadrant
