import Lib.ValuedLattice.Closure

/-!
# Attainment on a complete metric lattice

Continuous submodular functions that have a lower bound
have a least minimizer. Take the join of each tail of
a sequence with summable errors. The tail joins decrease
to a minimizer. Compactness is unnecessary.
-/

noncomputable section
open MetricLattice ValuedLattice CompleteMetricLattice Filter Topology Set
namespace HeightGeometry.Optimization
variable {L : Type*} [CompleteMetricLattice L] (f : L → ℝ) (cont : Continuous f)
  (low : BddBelow (range f))
  (sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y)

include cont low sub

theorem attains : ∃ u, ∀ v, f u ≤ f v := by
  let m := ⨅ x, f x
  have lb (x) : m ≤ f x := ciInf_le low x
  obtain ⟨r,s,p,t⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  choose x b using fun n : ℕ => exists_lt_of_ciInf_lt (f := f)
    (show m < m + (r n - r (n+1)) from lt_add_of_pos_right _ (sub_pos.mpr (s (Nat.lt_succ_self n))))
  let a (n : ℕ) : ℕ → L := Nat.rec (x n) (fun k y => y ⊔ x (n+k+1))
  have zero (n) : a n 0 = x n := rfl
  have add (n k) : a n (k+1) = a n k ⊔ x (n+k+1) := rfl
  have mono (n) : Monotone (a n) := monotone_nat_of_le_succ fun k => by
    rw [add]; exact le_sup_left
  have price (n k) : f (a n k) ≤ m + r n - r (n+k+1) := by
    induction k with
    | zero => rw [zero,Nat.add_zero]; linarith only [b n]
    | succ k ih =>
      rw [add,show n + (k+1) = n+k+1 from rfl]
      linarith only [ih,b (n+k+1),sub (a n k) (x (n+k+1)),lb (a n k ⊓ x (n+k+1))]
  have drop (n k : ℕ) : a (n+1) k ≤ a n (k+1) := by
    induction k with
    | zero => rw [zero,add,Nat.add_zero]; exact le_sup_right
    | succ k ih =>
      rw [add,add n (k+1),show n+1+k = n+(k+1) by omega]
      exact sup_le_sup ih le_rfl
  choose y lim using fun n => exists_tendsto_of_monotone (mono n)
    (fun _ => val_mono le_top)
  have small (n) : f (y n) ≤ m + r n :=
    le_of_tendsto (cont.continuousAt.tendsto.comp (lim n))
      (Eventually.of_forall fun k => (price n k).trans (sub_le_self _ (p _).le))
  have anti : Antitone y := antitone_nat_of_succ_le fun n =>
    le_of_tendsto (lim (n+1)) (Eventually.of_forall fun k =>
      (drop n k).trans ((mono n).ge_of_tendsto (lim n) (k+1)))
  obtain ⟨z,e⟩ := exists_tendsto_of_antitone anti (fun _ => val_nonneg _)
  have t' : Tendsto r atTop (𝓝 0) := t.mono_right nhdsWithin_le_nhds
  have best : f z ≤ m + 0 := le_of_tendsto_of_tendsto
    (cont.continuousAt.tendsto.comp e) (tendsto_const_nhds.add t') (Eventually.of_forall small)
  rw [add_zero] at best
  exact ⟨z,fun v => best.trans (lb v)⟩

theorem least_minimum : ∃ u, (∀ v, f u ≤ f v) ∧ ∀ v, f v ≤ f u → u ≤ v := by
  obtain ⟨x,r⟩ := attains f cont low sub
  obtain ⟨u,_,h⟩ := exists_minimal_of_isClosed (isClosed_le cont (continuous_const
    (y := f x))) x (le_refl (f x))
  have e : f u ≤ f x := h.1
  refine ⟨u,fun v => e.trans (r v),fun v l => ?_⟩
  have a : f (u ⊓ v) ≤ f x := by linarith only [e,l,sub u v,r (u ⊔ v)]
  exact (h.2 a inf_le_left).trans inf_le_right

end HeightGeometry.Optimization
