import LocalCriterion
import ProjectionSamples

/-!
# Recovering the projection value at individual points

Every score below the squared norm of the projection can be
attained at almost all points with the same positive scale.
No higher score can occur at infinitely many points at a
fixed scale.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A} {b : ℝ}

/-- The same finite system and the same radius work off its
marks. The new test direction is the fibre of this system. -/
theorem projection_approached
    (nearest : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P)
    (below : b < ‖P‖^2) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ᶠ s in cofinite, ∀ t : ℝ≥0, t ≤ r →
      ∃ x, t * b ≤ localScore Ω s t x := by
  let Q := fun a : LimitBundleFiltration A => 2*⟪Ω,a⟫ - ‖a‖^2
  have cont : Continuous Q := by unfold Q; fun_prop
  have strict : b < Q P := by
    unfold Q
    rw [show ⟪Ω,P⟫ = ‖P‖^2 from nearest.apply_self_eq_norm_sq]
    linarith
  obtain ⟨_,⟨I,fin,ν,z,c,rfl⟩,good⟩ :=
    ((mem_closure_iff_frequently.mp nearest.mem).and_eventually
      ((cont.tendsto P).eventually_const_lt strict)).exists
  let r := (c * Nat.card I + 1 : ℝ≥0)⁻¹
  have bound : r * (c * Nat.card I) ≤ 1 := inv_mul_le_one_of_le₀ le_self_add zero_le
  refine ⟨r,by unfold r; positivity,?_⟩
  filter_upwards [(Set.finite_range ν).eventually_cofinite_notMem] with s off
  intro t small
  have scale : t * c * Nat.card I ≤ 1 + t*c := by
    rw [mul_assoc]
    exact le_add_right ((mul_le_mul_of_nonneg_right small zero_le).trans bound)
  exact ⟨_,(mul_le_mul_of_nonneg_left good.le t.coe_nonneg).trans
    (score_off_marks (z := z) off scale)⟩

/-- The supremum over scales of the frequent scores equals
the squared norm of the projection. Only one point at a time
is needed to define the scores. -/
theorem projection_value (finite : Ω.HasFiniteDegree)
    (nearest : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P) :
    IsLUB {b : ℝ | ∃ t : ℝ≥0, 0 < t ∧ ∃ᶠ s in cofinite, ∃ x, t * b ≤ localScore Ω s t x}
      (‖P‖^2) := by
  refine ⟨?_,?_⟩
  · rintro b ⟨t,pos,often⟩
    exact frequent_score_bound finite nearest pos often
  intro c upper
  by_contra! larger
  obtain ⟨b,lt,below⟩ := exists_between larger
  obtain ⟨r,pos,good⟩ := projection_approached nearest below
  exact lt.not_ge (upper (a := b) ⟨r,pos,good.frequently.mono fun _ hs => hs r le_rfl⟩)

end JetGeometry
