import FiniteSupports

/-!
# One common shift for all subset minima

Pay the positive part of each ordered difference once.
For a given subset, try each possible minimum i. Subtract
the prices of its differences with that subset. If i is
a minimum nothing is lost. Otherwise the loss covers the
distance from i to the minimum.
-/

noncomputable section
open MetricLattice ValuedLattice Set HeightGeometry.Joins
open scoped BigOperators

namespace HeightGeometry.Columns
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {Ω I : Type} [Fintype I] {r : Ω → E →ₗ[ℝ] ℝ}
  (X : I → E)

/-- A common shift for the labels of a finite list. -/
def compensation (r : Ω → E →ₗ[ℝ] ℝ) (X : I → E) (ω : Ω) : ℝ :=
  ∑ p : I × I, max 0 (r ω (X p.1-X p.2))

theorem shifted_minimum (s : Finset I) (hs : s.Nonempty) :
    Polyhedral r (fun ω => s.inf' hs fun i => compensation r X ω+r ω (X i)) := by
  classical
  let W (p : I × I) (ω : Ω) := max 0 (r ω (X p.1-X p.2))
  let lost (i : I) := Finset.univ.filter (fun p : I × I => p.1=i ∧ p.2 ∈ s)
  let keep (i : I) := Finset.univ \ lost i
  let offer (i : I) (ω : Ω) := (∑ p ∈ keep i, W p ω)+r ω (X i)
  have support (i : I) : Polyhedral r (offer i) := by
    apply Polyhedral.add
    · exact Polyhedral.sum (keep i) fun p _ =>
        Polyhedral.zero.max (Polyhedral.single (X p.1-X p.2))
    exact .single _
  have eq (ω : Ω) : (s.inf' hs fun i => compensation r X ω+r ω (X i)) =
      s.sup' hs (fun i => offer i ω) := by
    have split (i : I) : (∑ p ∈ keep i, W p ω)+(∑ p ∈ lost i, W p ω) =
        compensation r X ω := Finset.sum_sdiff (Finset.subset_univ (lost i))
    obtain ⟨j,hj,e⟩ := Finset.exists_mem_eq_inf' hs (fun i => compensation r X ω+r ω (X i))
    have le (k : I) (hk : k ∈ s) : r ω (X j) ≤ r ω (X k) :=
      le_of_add_le_add_left (e.ge.trans (Finset.inf'_le _ hk))
    rw [e]
    refine le_antisymm ?_ (Finset.sup'_le _ _ ?_)
    · have zero : (∑ p ∈ lost j, W p ω) = 0 := by
        apply Finset.sum_eq_zero
        rintro ⟨a,b⟩ hab
        obtain ⟨e,hb⟩ := (Finset.mem_filter.mp hab).2
        change a=j at e
        subst a
        exact max_eq_left (by rw [map_sub]; exact sub_nonpos.mpr (le b hb))
      have all := split j
      rw [zero,add_zero] at all
      exact (show _ = offer j ω by rw [← all]).le.trans
        (Finset.le_sup' (fun i => offer i ω) hj)
    intro i _
    have hmem : (i,j) ∈ lost i := by simp [lost,hj]
    have loss := Finset.single_le_sum (f := fun p => W p ω)
      (fun p _ => le_max_left _ _) hmem
    have lo : r ω (X i)-r ω (X j) ≤ ∑ p ∈ lost i, W p ω :=
      le_trans (by rw [← map_sub]; exact le_max_right _ _) loss
    unfold offer
    linarith only [lo,split i]
  simp_rw [eq]
  exact Polyhedral.sup s hs fun i _ => support i

end HeightGeometry.Columns
