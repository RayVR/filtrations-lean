import Filtrations.Information.Uniform

/-!
# Partitions on a disjoint union

A tagged observation discloses the summand before the local observation.
Conditional information adds with the probabilities of the two summands.
-/

noncomputable section
open Finset Real

namespace Filtrations.Observation
variable {Ω Ψ : Type*}

def block (X : Observation Ω) (Y : Observation Ψ) : Observation (Ω ⊕ Ψ) :=
  observe (Sum.map (Quotient.mk (OrderDual.ofDual X)) (Quotient.mk (OrderDual.ofDual Y)))

@[simp] theorem same_left {X : Observation Ω} {Y : Observation Ψ} {i j : Ω} :
    (block X Y).same (.inl i) (.inl j) ↔ X.same i j := by
  rw [block,same_observe,Sum.map_inl,Sum.map_inl,Sum.inl.injEq]
  exact Quotient.eq

@[simp] theorem same_right {X : Observation Ω} {Y : Observation Ψ} {i j : Ψ} :
    (block X Y).same (.inr i) (.inr j) ↔ Y.same i j := by
  rw [block,same_observe,Sum.map_inr,Sum.map_inr,Sum.inr.injEq]
  exact Quotient.eq

@[simp] theorem separate {X : Observation Ω} {Y : Observation Ψ} {i : Ω} {j : Ψ} :
    ¬(block X Y).same (.inl i) (.inr j) := by simp [block]

@[simp] theorem separate' {X : Observation Ω} {Y : Observation Ψ} {i : Ψ} {j : Ω} :
    ¬(block X Y).same (.inr i) (.inl j) := by simp [block]

def restrictLeft (Z : Observation (Ω ⊕ Ψ)) : Observation Ω :=
  OrderDual.toDual (Setoid.comap Sum.inl (OrderDual.ofDual Z))

def restrictRight (Z : Observation (Ω ⊕ Ψ)) : Observation Ψ :=
  OrderDual.toDual (Setoid.comap Sum.inr (OrderDual.ofDual Z))

theorem le_block_iff {Z : Observation (Ω ⊕ Ψ)} {X : Observation Ω} {Y : Observation Ψ} :
    Z ≤ block X Y ↔ restrictLeft Z ≤ X ∧ restrictRight Z ≤ Y := by
  constructor
  · intro hz
    exact ⟨le_iff.mpr fun i j h => le_iff.mp hz (.inl i) (.inl j) (same_left.mpr h),
      le_iff.mpr fun i j h => le_iff.mp hz (.inr i) (.inr j) (same_right.mpr h)⟩
  rintro ⟨hl,hr⟩
  apply le_iff.mpr
  rintro (i|i) (j|j) he
  · exact le_iff.mp hl i j (same_left.mp he)
  · exact (separate he).elim
  · exact (separate' he).elim
  exact le_iff.mp hr i j (same_right.mp he)

theorem block_mono {X X' : Observation Ω} {Y Y' : Observation Ψ}
    (hx : X ≤ X') (hy : Y ≤ Y') : block X Y ≤ block X' Y' := by
  apply le_block_iff.mpr
  exact ⟨le_iff.mpr fun _ _ he => same_left.mpr (coarsen hx he),
    le_iff.mpr fun _ _ he => same_right.mpr (coarsen hy he)⟩

theorem block_join (X U : Observation Ω) (Y V : Observation Ψ) :
    block X Y ⊔ block U V = block (X ⊔ U) (Y ⊔ V) := by
  apply le_antisymm
  · exact sup_le (block_mono le_sup_left le_sup_left) (block_mono le_sup_right le_sup_right)
  apply le_iff.mpr
  rintro (i|i) (j|j) <;> simp

theorem block_top : block (⊤ : Observation Ω) (⊤ : Observation Ψ) = ⊤ := by
  apply top_le_iff.mp
  exact le_block_iff.mpr ⟨le_top,le_top⟩

variable [Fintype Ω] [Fintype Ψ]

/-- The mass of the first set of outcomes. -/
def share (Ω Ψ : Type*) [Fintype Ω] [Fintype Ψ] : ℝ :=
  (Fintype.card Ω : ℝ) / ((Fintype.card Ω : ℝ) + Fintype.card Ψ)

variable [Nonempty Ω] [Nonempty Ψ]

theorem share_pos : 0 < share Ω Ψ := by
  have hl : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  unfold share
  positivity

theorem uniform_left (i : Ω) : uniform (Sum.inl i : Ω ⊕ Ψ) = share Ω Ψ * uniform i := by
  have hl : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [uniform,Fintype.card_sum,Nat.cast_add,share]
  field_simp

theorem uniform_right (i : Ψ) : uniform (Sum.inr i : Ω ⊕ Ψ) = share Ψ Ω * uniform i := by
  have hr : (Fintype.card Ψ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [uniform,Fintype.card_sum,Nat.cast_add,share]
  rw [add_comm (Fintype.card Ψ : ℝ)]
  field_simp

theorem mass_left (X : Observation Ω) (Y : Observation Ψ) (i : Ω) :
    (block X Y).mass uniform (.inl i) = share Ω Ψ * X.mass uniform i := by
  classical
  simp only [mass, Fintype.sum_sum_type,same_left,separate,if_false,sum_const_zero,add_zero,
    uniform_left,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem mass_right (X : Observation Ω) (Y : Observation Ψ) (i : Ψ) :
    (block X Y).mass uniform (.inr i) = share Ψ Ω * Y.mass uniform i := by
  classical
  simp only [mass, Fintype.sum_sum_type,same_right,separate',if_false,sum_const_zero,zero_add,
    uniform_right,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp

private theorem local_entropy (X : Observation Ω) {w : ℝ} (hw : 0 < w) :
    (∑ i, w * uniform i * log (w * X.mass uniform i)) =
      w * (log w - uniformRank Ω X) := by
  have ht (i : Ω) : w * uniform i * log (w * X.mass uniform i) =
      w * (uniform i * log w + uniform i * log (X.mass uniform i)) := by
    rw [log_mul hw.ne' (mass_pos uniform uniform_pos X i).ne']
    ring
  simp only [ht, ← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,uniform_sum,
    uniformRank_apply,entropy]
  ring

theorem entropy_block (X : Observation Ω) (Y : Observation Ψ) :
    uniformRank (Ω ⊕ Ψ) (block X Y) =
      share Ω Ψ * (uniformRank Ω X - log (share Ω Ψ)) +
      share Ψ Ω * (uniformRank Ψ Y - log (share Ψ Ω)) := by
  rw [uniformRank_apply,entropy,Fintype.sum_sum_type]
  simp only [uniform_left,uniform_right,mass_left,mass_right]
  rw [local_entropy X share_pos,local_entropy Y share_pos]
  ring

theorem conditional_block (X Y T : Observation Ω) (U V W : Observation Ψ) :
    (uniformRank (Ω ⊕ Ψ)).conditional (block X U) (block Y V) (block T W) =
      share Ω Ψ * (uniformRank Ω).conditional X Y T +
      share Ψ Ω * (uniformRank Ψ).conditional U V W := by
  simp only [Rank.conditional,block_join,entropy_block]
  ring

end Filtrations.Observation
