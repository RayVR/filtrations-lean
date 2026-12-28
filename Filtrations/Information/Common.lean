import Filtrations.Geometry.Modular
import Filtrations.Information.Entropy

/-!
# Common information and intermediate points

The meet is the finest common deterministic observation. A segment
between two observations exists exactly when the two observations are
independent conditional on the meet.
-/

noncomputable section
namespace Filtrations.Observation

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)

theorem between_iff_independent (X Y : Observation Ω) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) :
    (∃ C, (shannon p hp hn).Between (Flag.single X) (Flag.single Y) C u v) ↔
      IndependentGiven p X Y (X ⊓ Y) :=
  ((shannon p hp hn).between_single_iff X Y hu hv hs).trans
    (modular_iff_independent p hp hn X Y)

theorem midpoint_iff_common (X Y : Observation Ω) :
    (∃ C, (shannon p hp hn).Between (Flag.single X) (Flag.single Y) C (1/2) (1/2)) ↔
      ∃ T, T ≤ X ∧ T ≤ Y ∧ IndependentGiven p X Y T := by
  rw [(shannon p hp hn).between_single_iff X Y (by norm_num) (by norm_num) (by norm_num),
    (shannon p hp hn).modularPair_iff]
  apply exists_congr
  intro T
  apply and_congr_right
  intro hx
  apply and_congr_right
  intro hy
  rw [(shannon p hp hn).conditional_of_common hx hy]
  exact entropy_defect_zero p hp hx hy

/-- An empty intersection in one common cell excludes every interior fraction. -/
theorem obstruction (X Y : Observation Ω) {a b : Ω} (hab : (X ⊓ Y).same a b)
    (hmiss : ∀ i, ¬(X.same a i ∧ Y.same b i))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : u + v = 1) :
    ¬ ∃ C, (shannon p hp hn).Between (Flag.single X) (Flag.single Y) C u v := by
  intro he
  have hi := (between_iff_independent p hp hn X Y hu hv hs).mp he a b hab
  have hz : joint p X Y a b = 0 := Finset.sum_eq_zero fun i _ => if_neg (hmiss i)
  rw [hz, zero_mul] at hi
  exact (mul_pos (mass_pos p hp X a) (mass_pos p hp Y b)).ne hi

end Filtrations.Observation
