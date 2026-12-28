import GaussianRead
import New.Model.Gaussian.Model.Rotation

/-!
# Real linear combinations in one apartment

Negating a coordinate gives an opposite filtration.
The inner product on the apartment is bilinear, even
though the full cone need not be a vector space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory CatZeroCone RealFiltration MetricLattice
  ValuedLattice CompleteMetricLattice Set Filter
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Angles
open FlatLaw
universe u
variable {L : Type u} [CompleteMetricLattice L]
  {U : Type*} [AddCommGroup U] [Module ℝ U]
  (F : U → RealFiltration L)
  (plus : ∀ x y, F (x+y) = F x ∔ F y)
  (times : ∀ (c : ℝ≥0) x, F ((c:ℝ) • x) = c • F x)

include times in
theorem at_zero : F 0 = 0 := by simpa using times 0 0

include plus times

theorem negative (x y : U) : ⟪F x,F (-y)⟫ = -⟪F x,F y⟫ := by
  have h := splits_map_neg F plus x y
  unfold Splits at h
  rw [← plus,add_neg_cancel,at_zero F times,CatZeroCone.inner_zero_right] at h
  linarith only [h]

theorem real_inner (x y : U) (a : ℝ) : ⟪F x,F (a • y)⟫ = a * ⟪F x,F y⟫ := by
  have good (c : ℝ) (hc : 0 ≤ c) :
      ⟪F x,F (c • y)⟫ = c * ⟪F x,F y⟫ := by
    rw [show F (c • y) = NNReal.mk c hc • F y from times ⟨c,hc⟩ y,
      CatZeroCone.inner_smul_right]
    rfl
  rcases le_total 0 a with h|h
  · exact good a h
  have eq := good (-a) (neg_nonneg.mpr h)
  rw [neg_smul,negative F plus times] at eq
  linarith only [eq]

theorem norm_sq (a : ℝ) (x : U) : ‖F (a • x)‖^2 = a^2 * ‖F x‖^2 := by
  rw [← CatZeroCone.inner_self,real_inner F plus times,CatZeroCone.inner_comm,
    real_inner F plus times,CatZeroCone.inner_self]
  ring

theorem unit_combination {x y : U} (hx : ‖F x‖ = 1) (hy : ‖F y‖ = 1) (a b : ℝ) :
    ‖F (a • x + b • y)‖^2 = a^2+b^2+2*a*b*⟪F x,F y⟫ := by
  rw [plus,norm_coneAdd_sq,norm_sq F plus times,norm_sq F plus times,
    real_inner F plus times,CatZeroCone.inner_comm,real_inner F plus times,
    CatZeroCone.inner_comm,hx,hy]
  ring

theorem common_measure (one : val (⊤ : L) = 1) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω)
      (D : Sublattice L) (E : L → Set Ω), Law D P E ∧ ∀ x, (F x).StepsIn D := by
  have zero := at_zero F times
  have flat : IsFlat (range F) := by
    apply isFlat_range (P := F) ⟨0,zero⟩ (· + ·)
    intro a b c
    have opp := negative F plus times a c
    have hi := CatZeroCone.inner_add_inner_le (F a) (F (b+c)) (F (-c))
    rw [← plus,add_neg_cancel_right] at hi
    have lo := CatZeroCone.inner_add_inner_le (F a) (F b) (F c)
    rw [← plus] at lo
    exact lo.antisymm' (by linarith only [hi,opp])
  obtain ⟨D,law,_,all⟩ := flat.exists_isDistributive
  have z := all 0 ⟨0,zero⟩
  have top : ⊤ ∈ D := by simpa only [step_zero,le_refl,ite_true] using! z 0
  have bot : ⊥ ∈ D := by simpa [step_zero,not_le.mpr (show (0:ℝ) < 1 from one_pos)] using! z 1
  obtain ⟨Ω,m,P,E,h⟩ := representation law top bot one
  exact ⟨Ω,m,P,D,E,h,fun x => all _ ⟨x,rfl⟩⟩

end HeightGeometry.Angles
