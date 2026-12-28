import FlatSquare
import New.Model.Gaussian.Model.Rotation

/-!
# The probability space of one coefficient frame

All vectors of coefficients in a fixed frame admit one
joint probability law. The same assertion for all images
under all local permutations would be stronger.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set Discrete Discrete.PartitionProfile CatZeroCone RankModule
open scoped ENNReal NNReal RealInnerProductSpace

namespace HeightGeometry.Frame

open FlatLaw
variable {K : Type} [Field K] (G : GaussianModel K)
local notation "W" => G.M.Sub Unit
local notation "seed(" ξ ")" => G.filtration (ofCoeffs (ξ))
local notation "Vec" => (Site →₀ ℝ)


theorem coefficient_flat : IsFlat (Set.range (fun ξ => seed(ξ))) := by
  let F (ξ : Vec) := seed(ξ)
  have zero : F 0 = 0 := by simp [F,ofCoeffs_zero,G.filtration_zero]
  have add : ∀ a b, F (a+b) = F a ∔ F b := G.filtration_ofCoeffs_add
  apply isFlat_range (P := F) ⟨0,zero⟩ (· + ·)
  intro a b c
  have opp := splits_map_neg F add a c
  unfold Splits at opp
  rw [← add,add_neg_cancel,zero,CatZeroCone.inner_zero_right] at opp
  have hi := CatZeroCone.inner_add_inner_le (F a) (F (b+c)) (F (-c))
  rw [← add,add_neg_cancel_right] at hi
  have lo := CatZeroCone.inner_add_inner_le (F a) (F b) (F c)
  rw [← add] at lo
  exact lo.antisymm' (by linarith only [hi,opp])

theorem one : val (⊤ : W) = 1 := by
  change dim (⊤ : W) = 1
  rw [dim_top]
  simp

theorem scale_coeff (c : ℝ≥0) (ξ : Vec) : seed(c • ξ) = c • seed(ξ) := by
  have profile : c • ofCoeffs ξ = ofCoeffs (c • ξ) :=
    by simpa using nnreal_smul_smul_ofCoeffs c 1 ξ
  rw [← profile,G.filtration_nnreal_smul]

/-- One distribution space suffices for every coefficient vector. -/
theorem flat_law :
    ∃ (Ω : Type 1) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω)
      (D : Sublattice W) (E : W → Set Ω),
      Law D P E ∧ ⊤ ∈ D ∧ ⊥ ∈ D ∧ ∀ ξ : Vec, (seed(ξ)).StepsIn D := by
  obtain ⟨D,law,_,all⟩ := (coefficient_flat G).exists_isDistributive
  have zero : (0 : RealFiltration W).StepsIn D :=
    all _ ⟨0,by simp [ofCoeffs_zero,G.filtration_zero]⟩
  have top : ⊤ ∈ D := by simpa only [step_zero,le_refl,ite_true] using! zero 0
  have bot : ⊥ ∈ D := by simpa [step_zero,not_le.mpr (show (0:ℝ) < 1 from one_pos)] using! zero 1
  obtain ⟨Ω,m,P,E,h⟩ := representation law top bot (one G)
  exact ⟨Ω,m,P,D,E,h,top,bot,fun ξ => all _ ⟨ξ,rfl⟩⟩

end HeightGeometry.Frame
