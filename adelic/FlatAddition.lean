import FlatReading

/-!
# Addition inside one flat

The lower inequality for a sum uses intersections of
levels. The upper inequality uses their unions. Both pass
to random variables on one countable set of thresholds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

universe u
namespace HeightGeometry.FlatLaw

variable {L : Type u} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {E : L → Set Ω}
  {V J A B : L}
variable {P : Measure Ω} [IsProbabilityMeasure P] {x y : RealFiltration L}
  {a b : ℝ}
open scoped CatZeroCone

namespace Law

theorem level_add (h : Law D P E) (hx : x.StepsIn D) (hy : y.StepsIn D)
    (hz : (x ∔ y).StepsIn D) (one : val (⊤ : L) = 1) (a b : ℝ) :
    ∀ᵐ ω ∂P, (a ≤ read E x ω → b ≤ read E y ω → a+b ≤ read E (x ∔ y) ω) ∧
      (a+b ≤ read E (x ∔ y) ω → a ≤ read E x ω ∨ b ≤ read E y ω) := by
  have low := h.mono (D.inf_mem (hx a) (hy b)) (hz (a+b)) (step_inf_step_le_step_coneAdd x y a b)
  have high := h.mono (hz (a+b)) (D.sup_mem (hx a) (hy b))
    (step_coneAdd_le le_sup_left le_sup_right le_rfl)
  filter_upwards [low,high,h.inf (hx a) (hy b),h.sup (hx a) (hy b),
    h.level hx one a,h.level hy one b,h.level hz one (a+b)] with ω lo hi meet join u v w
  exact ⟨fun l r => w.mp (lo (meet.mpr ⟨u.mpr l,v.mpr r⟩)),fun z =>
    Or.imp u.mp v.mp (join.mp (hi (w.mpr z)))⟩

private theorem from_bounds {u v w : ℝ}
    (h : ∀ a b : ℚ, ((a:ℝ) ≤ u → (b:ℝ) ≤ v → (a:ℝ)+b ≤ w) ∧
      ((a:ℝ)+b ≤ w → (a:ℝ) ≤ u ∨ (b:ℝ) ≤ v)) :
    w = u+v := by
  apply le_antisymm
  · by_contra! lt
    obtain ⟨a,hua,ha⟩ := exists_rat_btwn (show u < w-v by linarith)
    obtain ⟨b,hvb,hb⟩ := exists_rat_btwn (show v < w-a by linarith)
    exact ((h a b).2 (by linarith)).elim hua.not_ge hvb.not_ge
  by_contra! lt
  obtain ⟨a,ha,hau⟩ := exists_rat_btwn (show w-v < u by linarith)
  obtain ⟨b,hb,hbv⟩ := exists_rat_btwn (show w-a < v by linarith)
  linarith only [(h a b).1 hau.le hbv.le,hb]

theorem add (h : Law D P E) (hx : x.StepsIn D) (hy : y.StepsIn D)
    (hz : (x ∔ y).StepsIn D) (one : val (⊤ : L) = 1) :
    read E (x ∔ y) =ᵐ[P] fun ω => read E x ω + read E y ω := by
  have good := ae_all_iff.mpr fun (a : ℚ) => ae_all_iff.mpr fun b : ℚ =>
    h.level_add hx hy hz one a b
  filter_upwards [good] with ω ok
  exact from_bounds ok

theorem scale (h : Law D P E) (hx : x.StepsIn D) (one : val (⊤ : L) = 1)
    {c : ℝ≥0} (pos : 0 < c) (hc : (c • x).StepsIn D) :
    read E (c • x) =ᵐ[P] fun ω => c * read E x ω := by
  have cp : (0:ℝ) < c := pos
  have good (a : ℚ) : ∀ᵐ ω ∂P, (a:ℝ) ≤ read E (c • x) ω ↔ (a:ℝ) ≤ c * read E x ω := by
    filter_upwards [h.level hx one (a/c),h.level hc one a] with ω w v
    rw [step_smul pos.ne'] at v
    exact v.symm.trans (w.trans (div_le_iff₀' cp))
  filter_upwards [ae_all_iff.mpr good] with ω hω
  rcases lt_trichotomy (read E (c • x) ω) (c * read E x ω) with lt|eq|gt
  · obtain ⟨q,l,r⟩ := exists_rat_btwn lt
    exact (l.not_ge ((hω q).mpr r.le)).elim
  · exact eq
  obtain ⟨q,l,r⟩ := exists_rat_btwn gt
  exact (l.not_ge ((hω q).mp r.le)).elim

end Law
end HeightGeometry.FlatLaw
