import Filtrations.Lattice.Rank
import Mathlib.Data.Setoid.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Observations on a finite probability space

An observation is a partition. The order is refinement, with the most
informative partition at the top. Entropy is the mean negative log mass
of the cell that contains the outcome.
-/

noncomputable section
open Classical Finset Real

namespace Filtrations

abbrev Observation (Ω : Type*) := (Setoid Ω)ᵒᵈ

namespace Observation

variable {Ω : Type*}

/-- Two outcomes give the same observation. -/
def same (X : Observation Ω) (a b : Ω) : Prop := OrderDual.ofDual X a b

/-- The partition induced by a finite observation map. -/
def observe {α : Type*} (f : Ω → α) : Observation Ω := OrderDual.toDual (Setoid.ker f)

@[simp] theorem same_observe {α : Type*} {f : Ω → α} {a b : Ω} :
    (observe f).same a b ↔ f a = f b := Iff.rfl

@[simp] theorem same_refl (X : Observation Ω) (a : Ω) : X.same a a :=
  (OrderDual.ofDual X).refl' a

theorem same_symm {X : Observation Ω} {a b : Ω} (h : X.same a b) : X.same b a :=
  (OrderDual.ofDual X).symm' h

theorem same_trans {X : Observation Ω} {a b c : Ω} (hab : X.same a b) (hbc : X.same b c) :
    X.same a c := (OrderDual.ofDual X).trans' hab hbc

theorem same_iff {X : Observation Ω} {a b : Ω} (hab : X.same a b) (c : Ω) :
    X.same a c ↔ X.same b c := ⟨same_trans (same_symm hab), same_trans hab⟩

theorem le_iff {X Y : Observation Ω} : X ≤ Y ↔ ∀ a b, Y.same a b → X.same a b :=
  ⟨fun h _ _ hab => h hab, fun h {_ _} hab => h _ _ hab⟩

theorem coarsen {X Y : Observation Ω} {a b : Ω} (h : X ≤ Y) (hab : Y.same a b) :
    X.same a b := le_iff.mp h a b hab

@[simp] theorem same_join {X Y : Observation Ω} {a b : Ω} :
    (X ⊔ Y).same a b ↔ X.same a b ∧ Y.same a b := Iff.rfl

@[simp] theorem same_bot (a b : Ω) : (⊥ : Observation Ω).same a b := trivial

theorem join_observe {α β : Type*} (f : Ω → α) (g : Ω → β) :
    observe f ⊔ observe g = observe (fun i => (f i, g i)) := by
  apply le_antisymm <;> rw [le_iff] <;> simp

variable [Fintype Ω] (p : Ω → ℝ)

/-- Probability of the cell of X that contains a. -/
def mass (X : Observation Ω) (a : Ω) : ℝ := ∑ i, if X.same a i then p i else 0

/-- Probability of the intersection of the two indicated cells. -/
def joint (X Y : Observation Ω) (a b : Ω) : ℝ :=
  ∑ i, if X.same a i ∧ Y.same b i then p i else 0

def entropy (X : Observation Ω) : ℝ := -(∑ i, p i * log (X.mass p i))

theorem mass_eq {X : Observation Ω} {a b : Ω} (hab : X.same a b) :
    X.mass p a = X.mass p b := by
  apply sum_congr rfl
  intro i _
  simp only [same_iff hab i]

theorem joint_eq {X Y : Observation Ω} {a b i : Ω} (ha : X.same a i) (hb : Y.same b i) :
    joint p X Y a b = (X ⊔ Y).mass p i := by
  apply sum_congr rfl
  intro j _
  simp only [same_join, same_iff ha j, same_iff hb j]

theorem mass_pos (hp : ∀ i, 0 < p i) (X : Observation Ω) (a : Ω) : 0 < X.mass p a := by
  unfold mass
  apply sum_pos'
  · intro i _
    split <;> [exact (hp i).le; exact le_rfl]
  · exact ⟨a, mem_univ a, by simpa using hp a⟩

theorem joint_nonneg (hp : ∀ i, 0 < p i) (X Y : Observation Ω) (a b : Ω) :
    0 ≤ joint p X Y a b := by
  exact sum_nonneg fun i _ => ite_nonneg (hp i).le le_rfl

theorem mass_bot (hn : ∑ i, p i = 1) (a : Ω) : (⊥ : Observation Ω).mass p a = 1 := by
  simp [mass, hn]

theorem entropy_bot (hn : ∑ i, p i = 1) : entropy p ⊥ = 0 := by
  simp [entropy, mass_bot p hn]

omit [Fintype Ω] in
private theorem cell_term_le (hp : ∀ i, 0 < p i) {X Y : Observation Ω}
    (h : X ≤ Y) (a b : Ω) :
    (if Y.same a b then p b else 0) ≤ if X.same a b then p b else 0 := by
  by_cases hy : Y.same a b
  · simp [hy, coarsen h hy]
  · simp only [if_neg hy]
    exact ite_nonneg (hp b).le le_rfl

theorem mass_anti (hp : ∀ i, 0 < p i) {X Y : Observation Ω} (h : X ≤ Y) (a : Ω) :
    Y.mass p a ≤ X.mass p a := sum_le_sum fun b _ => cell_term_le p hp h a b

theorem entropy_strict (hp : ∀ i, 0 < p i) : StrictMono (entropy p) := by
  intro X Y hxy
  have hn : ¬ Y ≤ X := not_le_of_gt hxy
  rw [le_iff] at hn
  push_neg at hn
  obtain ⟨a,b,hx,hy⟩ := hn
  have hs : Y.mass p a < X.mass p a :=
    sum_lt_sum (fun i _ => cell_term_le p hp hxy.le a i)
      ⟨b, mem_univ b, by simpa [hx, hy] using hp b⟩
  unfold entropy
  apply neg_lt_neg
  apply sum_lt_sum
  · exact fun i _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (mass_pos p hp Y i) (mass_anti p hp hxy.le i)) (hp i).le
  · exact ⟨a, mem_univ a, mul_lt_mul_of_pos_left
      (Real.log_lt_log (mass_pos p hp Y a) hs) (hp a)⟩

end Observation
end Filtrations
