import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# The simultaneous prime bound for a fixed labelled matrix

Fix the column profiles and vary only their real shifts. The global
log volume gives a function J of the shifts. The local values at the
chosen shifts give a number for each prime. The row probabilities must
give a subgradient of this same J.

This file isolates the finite matrix condition in the arithmetic
Gaussian construction. The existence of the global and local functions
for all profiles is a separate theorem in the public proof.
-/

noncomputable section
open Finset Real Set

namespace Filtrations.Arithmetic

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ]

/-- The constraints on rows, before imposing a condition on column sums. -/
structure Allocation (v : Matrix ρ κ ℤ) (w : ρ → κ → ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  support : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1

def column (w : ρ → κ → ℝ) (i : κ) : ℝ := ∑ j, w j i

/-- A subgradient at the fixed shifts β, tested at every shift vector γ. -/
def Supports (J : (κ → ℝ) → ℝ) (β s : κ → ℝ) : Prop :=
  ∀ γ, J β + ∑ i, s i * (γ i - β i) ≤ J γ

/-- Sum of the row entropies plus the mean logarithmic entry sizes. -/
def score (v : Matrix ρ κ ℤ) (w : ρ → κ → ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * log |(v j i : ℝ)| + negMulLog (w j i))

/-- The positive primes form the index set. -/
def loss (J₀ : ℝ) (Δ : Nat.Primes → ℝ) (P : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ P, log (p.val : ℝ) * (J₀ - Δ p)

/-- At each finite set of primes and positive error, an allocation
exists with support on the nonzero entries and the required subgradient. -/
def PrimeBound (v : Matrix ρ κ ℤ) (J : (κ → ℝ) → ℝ) (β : κ → ℝ)
    (Δ : Nat.Primes → ℝ) : Prop :=
  ∀ P ε, 0 < ε → ∃ w, Allocation v w ∧ Supports J β (column w) ∧
    loss (J β) Δ P ≤ score v w + ε

variable {v : Matrix ρ κ ℤ} {w : ρ → κ → ℝ}

omit [Fintype ρ] in
theorem Allocation.le_one (hw : Allocation v w) (j : ρ) (i : κ) : w j i ≤ 1 :=
  (single_le_sum (f := w j) (fun i _ => hw.nonneg j i) (mem_univ i)).trans_eq (hw.row j)

theorem Allocation.total (hw : Allocation v w) :
    ∑ i, column w i = (Fintype.card ρ : ℝ) := by
  unfold column
  rw [sum_comm]
  simp [hw.row]

omit [Fintype ρ] [Fintype κ] in
private theorem coord (j : ρ) (i : κ) :
    Continuous (fun w : ρ → κ → ℝ => w j i) :=
  (continuous_apply i).comp (continuous_apply j)

theorem score_continuous (v : Matrix ρ κ ℤ) :
    Continuous (score v) := by
  unfold score
  apply continuous_finset_sum
  intro j _
  apply continuous_finset_sum
  intro i _
  exact ((coord j i).mul continuous_const).add (Real.continuous_negMulLog.comp (coord j i))

omit [Fintype ρ] in
private theorem rows_closed (v : Matrix ρ κ ℤ) :
    IsClosed {w : ρ → κ → ℝ | Allocation v w} := by
  have he : {w : ρ → κ → ℝ | Allocation v w} =
      {w | ∀ j i, 0 ≤ w j i} ∩ {w | ∀ j i, v j i = 0 → w j i = 0} ∩
      {w | ∀ j, ∑ i, w j i = 1} := by
    ext w
    exact ⟨fun h => ⟨⟨h.nonneg,h.support⟩,h.row⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  simp only [setOf_forall]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun j => isClosed_iInter fun i =>
      isClosed_le continuous_const (coord j i)
  · exact isClosed_iInter fun j => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (coord j i) continuous_const
  exact isClosed_iInter fun j => isClosed_eq
    (continuous_finset_sum _ fun i _ => coord j i) continuous_const

/-- The column constraints can be infinite in number. They still give
a closed subset of a compact cube. -/
theorem feasible_compact (v : Matrix ρ κ ℤ) (J : (κ → ℝ) → ℝ) (β : κ → ℝ) :
    IsCompact {w : ρ → κ → ℝ | Allocation v w ∧ Supports J β (column w)} := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ρ → κ → ℝ)) (b := 1))
  · rw [setOf_and]
    apply (rows_closed v).inter
    unfold Supports
    rw [setOf_forall]
    apply isClosed_iInter
    intro γ
    apply isClosed_le _ continuous_const
    apply continuous_const.add
    apply continuous_finset_sum
    intro i _
    exact (continuous_finset_sum _ fun j _ => coord j i).mul continuous_const
  exact fun _ hw => ⟨hw.1.nonneg,hw.1.le_one⟩

/-- The same allocation works at every finite set of primes, without
error. In particular, no limiting subgradient has to be chosen separately. -/
theorem primeBound_iff (v : Matrix ρ κ ℤ) (J : (κ → ℝ) → ℝ) (β : κ → ℝ)
    (Δ : Nat.Primes → ℝ) :
    PrimeBound v J β Δ ↔
    ∃ w, Allocation v w ∧ Supports J β (column w) ∧ ∀ P, loss (J β) Δ P ≤ score v w := by
  constructor
  · intro h
    obtain ⟨w,hw,hs,_⟩ := h ∅ 1 zero_lt_one
    obtain ⟨y,hy,hm⟩ := (feasible_compact v J β).exists_isMaxOn ⟨w,hw,hs⟩
      (score_continuous v).continuousOn
    refine ⟨y,hy.1,hy.2,fun P => le_of_forall_pos_le_add ?_⟩
    intro ε hε
    obtain ⟨x,hx,hxs,hb⟩ := h P ε hε
    exact hb.trans (add_le_add (hm (show Allocation v x ∧ Supports J β (column x) from
      ⟨hx,hxs⟩)) le_rfl)
  rintro ⟨w,hw,hs,hb⟩ P ε hε
  exact ⟨w,hw,hs,le_add_of_le_of_nonneg (hb P) hε.le⟩

end Filtrations.Arithmetic
