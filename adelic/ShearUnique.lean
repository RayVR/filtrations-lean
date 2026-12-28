import ShearDensity
import LocalMoments

/-!
# Uniqueness from all lines of negative slope

The functions may grow exponentially along the diagonal.
No global integrability on the plane is required.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines

variable {F G : ℝ → ℝ → ℝ} {C D a b t : ℝ}


theorem unique (h : Decays F C) (g : Decays G D)
    (same : ∀ t : ℝ, |t| < 1/2 → ∀ s : ℝ, (∫ r, F (s+t*r) r) = ∫ r, G (s+t*r) r) :
    F = G := by
  funext s
  have hf := h.finite s
  have hg := g.finite s
  have eq : horizontal F s = horizontal G s := by
    apply measure_moments (h.exp_moment s) (g.exp_moment s)
    intro n
    rw [h.moment_eq,g.moment_eq,moments h g same n 0 (by norm_num)]
  have ae := (withDensity_eq_iff_of_sigmaFinite
    (h.density_meas s).coe_nnreal_ennreal.aemeasurable
    (g.density_meas s).coe_nnreal_ennreal.aemeasurable).mp eq
  apply Measure.eq_of_ae_eq (μ := volume) _ (h.continuous continuous_const continuous_id')
    (g.continuous continuous_const continuous_id')
  filter_upwards [ae] with r hr
  have e : density F s r = density G s r := ENNReal.coe_injective hr
  rw [← h.density_val,← g.density_val,e]

/-- The overlap as a function of the two separate shifts. -/
def BoundedByEntries (F : ℝ → ℝ → ℝ) (A B : ℝ) : Prop :=
  Continuous (Function.uncurry F) ∧
  ∀ u v, 0 ≤ F u v ∧ F u v ≤ min (exp (u+A)) (exp (v+B))

theorem BoundedByEntries.decay (h : BoundedByEntries F a b) :
    Decays (fun s r => F (s-r/2) (s+r/2)) (max a b) := by
  refine ⟨h.1.comp (show Continuous (fun p : ℝ × ℝ => (p.1-p.2/2,p.1+p.2/2)) by fun_prop),
    fun s r => ⟨(h.2 _ _).1,(h.2 _ _).2.trans ?_⟩⟩
  rcases le_total 0 r with pos|neg
  · refine (min_le_left _ _).trans (exp_le_exp.mpr ?_)
    rw [abs_of_nonneg pos]
    linarith only [le_max_left a b]
  refine (min_le_right _ _).trans (exp_le_exp.mpr ?_)
  rw [abs_of_nonpos neg]
  linarith only [le_max_right a b]

theorem determine (h : BoundedByEntries F a b) (g : BoundedByEntries G C D)
    (same : ∀ p q : ℝ, 0 < p → 0 < q → p+q=1 → ∀ s : ℝ,
      (∫ r, F (s-q*r) (s+p*r)) = ∫ r, G (s-q*r) (s+p*r)) : F = G := by
  have eq : (fun s r : ℝ => F (s-r/2) (s+r/2)) = fun s r => G (s-r/2) (s+r/2) := by
    refine unique h.decay g.decay ?_
    intro t ht s
    obtain ⟨lo,hi⟩ := abs_lt.mp ht
    have l (r : ℝ) : s+t*r-r/2 = s-(1/2-t)*r := by ring
    have u (r : ℝ) : s+t*r+r/2 = s+(1/2+t)*r := by ring
    simp only [l,u]
    exact same _ _ (by linarith only [lo]) (by linarith only [hi]) (by ring) s
  funext u v
  have k := congrFun (congrFun eq ((u+v)/2)) (v-u)
  rwa [show (u+v)/2-(v-u)/2 = u by ring,show (u+v)/2+(v-u)/2 = v by ring] at k

end HeightGeometry.Lines
