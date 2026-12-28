import SelectionSupport
import SupportOrder

/-!
# Meets of the selected supports

A minimum that is itself a support has a representative.
It must be the meet. This permits an arbitrary finite
intersection after the common shift.
-/

noncomputable section
open MeasureTheory MetricLattice ValuedLattice Set HeightGeometry.Joins
namespace HeightGeometry.Columns
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L]
  {Ω I J : Type} [MeasurableSpace Ω] {r : Ω → E →ₗ[ℝ] ℝ}
  {P : Measure Ω} {u : E → L} {X : I → Ω → ℝ}
  (ir : ∀ x, Integrable (fun ω => r ω x) P)
  (values : Values u r P) (closed : ∀ f, Selection X f → Polyhedral r f)

variable {s : Finset J} {F : J → Ω → ℝ} {B : J → L}

omit [MeasurableSpace Ω] [MetricLattice L] in
theorem sup_rep (hs : s.Nonempty)
    (each : ∀ i ∈ s, Represents u r (F i) (B i)) :
    Represents u r (fun ω => s.sup' hs fun i => F i ω) (s.sup' hs B) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp only [Finset.sup'_singleton]; exact each i (by simp)
  | cons i t hi ne ih =>
    simp only [Finset.sup'_cons ne]
    exact (each i (by simp)).max (ih fun j hj => each j (by simp [hj]))

include ir values closed

theorem meet_rep {f g : Ω → ℝ} {A D : L} (sf : Selection X f) (sg : Selection X g)
    (ha : Represents u r f A) (hd : Represents u r g D) :
    Represents u r (fun ω => min (f ω) (g ω)) (A ⊓ D) := by
  obtain ⟨Q,hq⟩ := (closed _ (sf.min sg)).exists_rep u
  have le : Q ≤ A ⊓ D := le_inf (hq.le values ha (fun _ => min_le_left ..))
    (hq.le values hd (fun _ => min_le_right ..))
  have eq : Q = A ⊓ D := eq_of_le_of_val_le le (by
    rw [ha.meet_value ir values hd,hq.value values])
  rwa [← eq]

theorem inf_rep (hs : s.Nonempty) (sel : ∀ i ∈ s, Selection X (F i))
    (each : ∀ i ∈ s, Represents u r (F i) (B i)) :
    Represents u r (fun ω => s.inf' hs fun i => F i ω) (s.inf' hs B) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp only [Finset.inf'_singleton]; exact each i (by simp)
  | cons i t hi ne ih =>
    simp only [Finset.inf'_cons ne]
    have st : ∀ j ∈ t, Selection X (F j) := fun j hj => sel j (by simp [hj])
    exact meet_rep ir values closed (sel i (by simp)) (Selection.inf ne st)
      (each i (by simp)) (ih st fun j hj => each j (by simp [hj]))

end HeightGeometry.Columns
