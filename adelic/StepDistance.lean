import ProjectionLoss

/-!
# The distance between two bounded flags

If corresponding steps have distance at most K and
jumps lie in [-B,B], then the squared distance between
the flags is at most 8 B² K.
-/

noncomputable section
open RealFiltration CatZeroCone MetricLattice MeasureTheory
open scoped RealInnerProductSpace
namespace JetGeometry
variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {B K : ℝ}

private theorem level_integral (x : RealFiltration L) :
    Integrable fun a => val (x.step a) - val (step (0 : RealFiltration L) a) := by
  simpa using x.integrable_val_inf_sub ⊤

private theorem bounded_level_loss (pos : 0 ≤ B) (bx : x.IsBounded B) (by' : y.IsBounded B)
    (bound : ∀ a, dist (x.step a) (y.step a) ≤ K) : relVal x y ≤ 2 * B * K := by
  have lower : (x ⊓ y).IsBounded B := ⟨le_inf bx.1 by'.1,inf_le_left.trans bx.2⟩
  refine bounded_lovasz_gap pos bx lower (u := val) (v := val)
    (level_integral x) (level_integral (x ⊓ y)) rfl rfl (fun a => ?_)
  have q := bound a
  rw [dist_eq_relVal_add_relVal] at q
  rw [step_inf]
  exact (le_add_of_nonneg_right (relVal_nonneg ..)).trans q

theorem bounded_step_distance (pos : 0 ≤ B) (bx : x.IsBounded B) (by' : y.IsBounded B)
    (bound : ∀ a, dist (x.step a) (y.step a) ≤ K) : dist x y ^ 2 ≤ 8 * B^2 * K := by
  have left := bounded_level_loss pos bx by' bound
  have right := bounded_level_loss pos by' bx (fun a => by rw [dist_comm]; exact bound a)
  have a := bx.inner_sub_inner_le x y
  have b := by'.inner_sub_inner_le y x
  rw [inner_self] at a
  rw [inner_self,CatZeroCone.inner_comm] at b
  rw [dist_sq_eq]
  linarith only [a,b,mul_le_mul_of_nonneg_left left pos,mul_le_mul_of_nonneg_left right pos]

end JetGeometry
