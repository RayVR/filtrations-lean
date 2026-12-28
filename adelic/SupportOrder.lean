import FiniteSupports

/-!
# Lattice order from prices of supports

The expected maximum gives the value of the join.
Modularity gives the expected minimum for the meet.
These two formulas certify the containments used to
adjoin columns with equal labels.
-/

noncomputable section
open MeasureTheory MetricLattice ValuedLattice Set

namespace HeightGeometry.Joins
variable {E : Type} [AddCommGroup E] [Module ℝ E] {L : Type*} [Lattice L] [MetricLattice L]
  {Ω : Type*} {r : Ω → E →ₗ[ℝ] ℝ} {u : E → L} {f g : Ω → ℝ} {B C : L}
variable [MeasurableSpace Ω] {P : Measure Ω}
  (ir : ∀ x, Integrable (fun ω => r ω x) P)

/-- A common expression for every join in a frame. -/
def Values (u : E → L) (r : Ω → E →ₗ[ℝ] ℝ) (P : Measure Ω) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (A : I → E),
    val (supAll (u ∘ A)) = ∫ ω, supAll (fun i => r ω (A i)) ∂P

theorem integrable_sup {I : Type} [Fintype I] [Nonempty I] {Y : I → Ω → ℝ}
    (each : ∀ i, Integrable (Y i) P) :
    Integrable (fun ω => supAll fun i => Y i ω) P := by
  have eq : (fun ω => supAll fun i => Y i ω) = supAll Y :=
    funext fun ω => (Finset.sup'_apply Finset.univ_nonempty Y ω).symm
  rw [eq]
  exact Finset.sup'_induction Finset.univ_nonempty Y (p := fun f => Integrable f P)
    (fun _ ha _ hb => ha.sup hb) (fun i _ => each i)

include ir in
theorem Polyhedral.integrable (h : Polyhedral r f) : Integrable f P := by
  obtain ⟨I,m,n,A,eq⟩ := h
  rw [funext eq]
  exact integrable_sup (Y := fun i ω => r ω (A i)) (fun i => ir _)

variable (values : Values u r P)
include values

theorem Represents.value (h : Represents u r f B) : val B = ∫ ω, f ω ∂P := by
  obtain ⟨I,m,n,A,rfl,eq⟩ := h
  rw [values I A,funext eq]

theorem Represents.le (h : Represents u r f B) (k : Represents u r g C)
    (le : ∀ ω, f ω ≤ g ω) : B ≤ C := by
  have eq := (h.max k).value values
  simp only [max_eq_right (le _)] at eq
  rw [← k.value values] at eq
  exact le_sup_left.trans_eq (eq_of_le_of_val_le le_sup_right eq.le).symm

include ir

theorem Represents.meet_value (h : Represents u r f B) (k : Represents u r g C) :
    val (B ⊓ C) = ∫ ω, min (f ω) (g ω) ∂P := by
  have a := h.polyhedral.integrable ir
  have b := k.polyhedral.integrable ir
  have eq : (∫ ω, min (f ω) (g ω) ∂P)+(∫ ω, Max.max (f ω) (g ω) ∂P) =
      (∫ ω, f ω ∂P)+(∫ ω, g ω ∂P) := by
    change (∫ ω, (f ⊓ g) ω ∂P)+(∫ ω, (f ⊔ g) ω ∂P) = _
    rw [← integral_add (a.inf b) (a.sup b),← integral_add a b]
    apply integral_congr_ae
    exact .of_forall fun ω => min_add_max _ _
  have q := val_sup_add_val_inf B C
  rw [h.value values,k.value values,(h.max k).value values] at q
  linarith only [q,eq]

theorem Represents.meet_le {a : Ω → ℝ} {A : L} (h : Represents u r f B)
    (k : Represents u r g C) (m : Represents u r a A)
    (low : ∀ ω, min (f ω) (g ω) ≤ a ω) (upper : ∀ ω, a ω ≤ g ω) :
    B ⊓ C ≤ A := by
  have le : B ⊓ A ≤ B ⊓ C := inf_le_inf_left _ (m.le values k upper)
  have eq : val (B ⊓ C) ≤ val (B ⊓ A) := by
    rw [h.meet_value ir values k,h.meet_value ir values m]
    have b := h.polyhedral.integrable ir
    exact integral_mono (b.inf (k.polyhedral.integrable ir)) (b.inf (m.polyhedral.integrable ir))
      fun ω => le_min (min_le_left _ _) (low ω)
  rw [← eq_of_le_of_val_le le eq]
  exact inf_le_right

end HeightGeometry.Joins
