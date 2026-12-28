import RankRecovery

/-!
# An asymptotic exchange inequality for degrees

The error is uniform on admissible pairs at a given stage.
On flags in a fixed interval the error grows only with its length.
The number of steps can vary without a bound.
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit Filter Topology RealFiltration
  MetricLattice Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "U" => (hyperfilter ℕ)
local notation "V" => Ultrapower (RealFiltration L)

variable {D : Set L} {g : ℕ → L → ℝ} {b : ℝ}
  {p : Ultrapower (RealFiltration L)}
  {x y : RealFiltration L} {R : ℝ} {w v : ℕ → RealFiltration L}

namespace Degree

open MeasureTheory

/-- Supermodularity up to a uniform error that tends to zero. -/
def Exchange (D : Set L) (g : ℕ → L → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, ∀ A ∈ D, ∀ B ∈ D,
    g k A + g k B ≤ g k (A ⊓ B) + g k (A ⊔ B) + ε

theorem finite_inf (hx : x.IsFinite) (hy : y.IsFinite) : (x ⊓ y).IsFinite := by
  apply (Set.Finite.image2 (· ⊓ ·) hx hy).subset
  rintro _ ⟨a,rfl⟩
  rw [step_inf]
  exact Set.mem_image2_of_mem (Set.mem_range_self _) (Set.mem_range_self _)

theorem finite_sup (hx : x.IsFinite) (hy : y.IsFinite) : (x ⊔ y).IsFinite := by
  apply (Set.Finite.image2 (· ⊔ ·) hx hy).subset
  rintro _ ⟨a,rfl⟩
  rw [step_sup]
  exact Set.mem_image2_of_mem (Set.mem_range_self _) (Set.mem_range_self _)

theorem integral_strip (a b : ℝ) (h : a ≤ b) :
    (∫ t, (Set.Ioc a b).indicator (1 : ℝ → ℝ) t) = b-a := by
  rw [integral_indicator_one measurableSet_Ioc,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr h)]

theorem strip_integrable (a b : ℝ) :
    Integrable ((Set.Ioc a b).indicator (1 : ℝ → ℝ)) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

theorem flag_exchange {G : L → ℝ} {δ : ℝ}
    (raw : ∀ A ∈ D, ∀ B ∈ D, G A + G B ≤ G (A ⊓ B) + G (A ⊔ B) + δ)
    (pos : 0 ≤ R) (bx : x.IsBounded R) (by' : y.IsBounded R)
    (fx : x.IsFinite) (fy : y.IsFinite) (sx : x.StepsIn D) (sy : y.StepsIn D) :
    lovasz G x + lovasz G y ≤ lovasz G (x ⊓ y) + lovasz G (x ⊔ y) + δ*(R- -R) := by
  rw [← integral_strip _ _ (neg_le_self pos)]
  have i := (finite_inf fx fy).integrable_sub G
  have j := (finite_sup fx fy).integrable_sub G
  unfold lovasz
  rw [← integral_add (fx.integrable_sub G) (fy.integrable_sub G),← integral_add i j,
    ← integral_const_mul,← integral_add _ ((strip_integrable (-R) R).const_mul δ)]
  all_goals try exact i.add j
  apply integral_mono ((fx.integrable_sub G).add (fy.integrable_sub G))
    ((i.add j).add ((strip_integrable (-R) R).const_mul δ))
  intro t
  simp only [Pi.add_apply,step_inf,step_sup,Set.indicator,Set.mem_Ioc,Pi.one_apply]
  split
  · linarith only [raw _ (sx t) _ (sy t)]
  next h =>
    by_cases lo : t ≤ -R
    · simp [bx.top _ lo,by'.top _ lo]
    have hi : R < t := lt_of_not_ge fun le => h ⟨not_le.mp lo,le⟩
    simp [bx.bot _ hi,by'.bot _ hi]

theorem Exchange.flags (law : Exchange D g) (pos : 0 ≤ R)
    (bw : ∀ k, (w k).IsBounded R) (bv : ∀ k, (v k).IsBounded R)
    (fw : ∀ k, (w k).IsFinite) (fv : ∀ k, (v k).IsFinite)
    (sw : ∀ k, (w k).StepsIn D) (sv : ∀ k, (v k).StepsIn D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in U, lovasz (g k) (w k) + lovasz (g k) (v k) ≤
      lovasz (g k) (w k ⊓ v k) + lovasz (g k) (w k ⊔ v k) + ε := by
  let δ := ε/(2*R+1)
  have hd : 0 < δ := by unfold δ; positivity
  have eq : δ*(2*R+1) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [law δ hd] with k hk
  refine (flag_exchange hk pos (bw k) (bv k) (fw k) (fv k) (sw k) (sv k)).trans ?_
  linarith only [hd,eq]

end Degree
end HeightGeometry
