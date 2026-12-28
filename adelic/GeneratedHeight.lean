import PencilChart
import DigitPressure

/-!
# Density of points of finite height

Each finite expression from partition profiles has finite
height. Clearing denominators at each occurrence of a pencil
allows arbitrary marks and an arbitrary observation point.
No bound on the heights is needed across the expressions.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
  Finset ParabolicBundle ModP Discrete EntropyCone DigitProfile RealFiltration
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}


theorem RankGenerated.finite_height {x : X} (h : RankGenerated X x) :
    ∃ b : ℝ, HeightLE x b := by
  induction h with
  | seed u =>
    refine ⟨0,fun Λ => ?_⟩
    rw [mul_zero,add_zero]
    exact (lipschitzHeight_point (A := X) u).le
  | scale c _ ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨c*b,fun Λ => ?_⟩
    rw [mul_zero,add_zero,lipschitzHeight_smul]
    have high := hb Λ
    rw [mul_zero,add_zero] at high
    exact mul_le_mul_of_nonneg_left high c.coe_nonneg
  | @fibre J inst ν s z p off inputs table ih =>
    have centered (i : J) : IsCentered (z i) := (inputs i).centered
    rw [(centered_response ν z p).mpr table]
    choose b hb using ih
    obtain ⟨C,high⟩ := finite_fibre_height (X := X) ν s off
    exact ⟨_,high hb⟩

theorem closure_finite_centered (X : FiltrationCone F) :
    closure {x : X | IsCentered x ∧ ∃ b : ℝ, HeightLE x b} = centered X := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ hx => hx.1.mem) isSubcone_centered.isClosed
  conv_lhs => rw [← centered_from_ranks]
  exact closure_mono fun _ hx => ⟨RankGenerated.centered hx,RankGenerated.finite_height hx⟩

end HeightGeometry
