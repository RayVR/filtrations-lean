import FibreAgreement

/-!
# A sequence of maps that sends each fixed point to infinity

At index n put poles at the first n elements of an enumeration
and at infinity. Choose a point x outside the list and put one
more pole at x+1. A translation of the target sends x to zero.
-/

noncomputable section
open ParabolicBundle OnePoint Filter

namespace JetGeometry

/-- Every fixed point eventually goes to infinity. At each index
one pair of adjacent points still goes to zero and infinity. -/
theorem exhausting_poles (F : Type) [Field F] [Countable F] [Infinite F] :
    ∃ (f g : ℕ → RationalMap F) (x : ℕ → F),
      (∀ n, (f n).degree = 1 ∧ (g n).degree ≤ n + 2) ∧
      (∀ p : OnePoint F, ∀ᶠ n in atTop, f n (g n p) = ∞) ∧
      (∀ n, f n (g n (x n)) = (0 : F)) ∧
      ∀ n, f n (g n (x n + 1 : F)) = ∞ := by
  classical
  obtain ⟨e,onto⟩ := exists_surjective_nat F
  let R := fun n => (Finset.range n).image e
  choose x fresh using fun n => Infinite.exists_notMem_finset (R n)
  let T (n) := insert ∞ (insert ((x n + 1 : F) : OnePoint F) ((R n).image OnePoint.some))
  choose g degree _ poles using fun n => prescribed_poles (T n) (by simp [T])
  have low (n) : ∃ y : F, g n (x n) = y := by
    cases h : g n (x n) with
    | infty =>
      have bad := (poles n (x n)).mp h
      simp [T,fresh] at bad
    | coe y => exact ⟨y,rfl⟩
  choose y hy using low
  let f (n) := affineLine (-y n) 1 one_ne_zero
  refine ⟨f,g,x,fun n => ⟨rfl,?_⟩,fun p => ?_,fun n => ?_,fun n => ?_⟩
  · rw [degree]
    have count : ((R n).image OnePoint.some).card ≤ n :=
      Finset.card_image_le.trans (Finset.card_image_le.trans (Finset.card_range n).le)
    exact (Finset.card_insert_le ..).trans
      (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (Nat.succ_le_succ count)))
  · have member : ∀ᶠ n in atTop, p ∈ T n := by
      cases p with
      | infty => exact Eventually.of_forall fun _ => by simp [T]
      | coe z =>
        obtain ⟨i,rfl⟩ := onto z
        filter_upwards [eventually_gt_atTop i] with n hi
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))))
    filter_upwards [member] with n hn
    rw [(poles n p).mpr hn]
    exact affine_infty ..
  · simp [f,hy]
  rw [(poles n _).mpr (by simp [T])]
  exact affine_infty ..

end JetGeometry
