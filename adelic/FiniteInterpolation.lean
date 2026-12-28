import FibreTail
import FibreSquareLoss

/-!
# Stability of interpolation on finite sets

Two interpolants of bounded degree which nearly agree at many
points are close. A bound on their jumps is unnecessary.
Only the tail at one of the given points sets the sample size.
-/

noncomputable section
open ParabolicBundle RankModule RealFiltration Subbundle BundleFiltration Filter Topology
open scoped NNReal

namespace JetGeometry
variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {x y : BundleFiltration M}
  {D ε : ℝ} {R : ℝ≥0} {S : Finset (OnePoint K)}

/-- The loss in the mean squared distance is at most four
times the product of the jump bound and the sum of degrees,
divided by the number of observations. -/
theorem sample_distance {E : ℝ} (hx : x.HasFiniteDegreeSteps) (hy : y.HasFiniteDegreeSteps)
    (cx : x.IsBounded R) (cy : y.IsBounded R) (dx : x.quotientDegree ≤ D)
    (dy : y.quotientDegree ≤ E)
    (near : ∀ s ∈ S, dist (x.map (fibre s)) (y.map (fibre s)) ≤ ε) :
    (S.card : ℝ) * (dist x y ^ 2 - ε ^ 2) ≤ 4 * R * (D + E) := by
  calc
    _ = ∑ _s ∈ S, (dist x y ^ 2 - ε ^ 2) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ s ∈ S, (dist x y ^ 2 - dist (x.map (fibre s)) (y.map (fibre s)) ^ 2) :=
      Finset.sum_le_sum fun s hs => sub_le_sub_left (pow_le_pow_left₀ dist_nonneg (near s hs) 2) _
    _ ≤ _ := (fibre_square_loss hx hy cx cy S).trans (by
      linarith only [mul_le_mul_of_nonneg_left dx R.coe_nonneg,
        mul_le_mul_of_nonneg_left dy R.coe_nonneg])

/-- Even with unrestricted jumps, one prescribed tail gives a
uniform bound on the diameter of the approximate interpolants. -/
theorem interpolant_diameter (hx : x.HasFiniteDegreeSteps) (hy : y.HasFiniteDegreeSteps)
    (dx : x.quotientDegree ≤ D) (dy : y.quotientDegree ≤ D) {v : OnePoint K → M.Filtration}
    (left : ∀ s ∈ S, dist (x.map (fibre s)) (v s) ≤ ε)
    (right : ∀ s ∈ S, dist (y.map (fibre s)) (v s) ≤ ε)
    {a : OnePoint K} (ha : a ∈ S) (tail : dist (v a) ((v a).truncate R) ≤ ε)
    (large : 8 * R * D ≤ S.card * ε ^ 2) : dist x y ≤ 9 * ε := by
  have small (s) (hs : s ∈ S) :
      dist ((x.truncate R).map (fibre s)) ((y.truncate R).map (fibre s)) ≤ 2 * ε := by
    rw [cut_fibre,cut_fibre]
    exact (cut_short ..).trans ((dist_triangle_right _ _ (v s)).trans
      ((add_le_add (left s hs) (right s hs)).trans_eq (two_mul ε).symm))
  have loss := sample_distance (cut_steps hx R) (cut_steps hy R)
    (x.isBounded_truncate R) (y.isBounded_truncate R) ((cut_degree hx R).trans dx)
    ((cut_degree hy R).trans dy) small
  have card : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨a,ha⟩
  rw [show 4 * (R:ℝ) * (D + D) = 8 * R * D by ring] at loss
  have low := le_of_mul_le_mul_left (loss.trans large) card
  have close : dist (x.truncate R) (y.truncate R) ≤ 3 * ε := by
    have ep := dist_nonneg.trans (left a ha)
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [low,sq_nonneg ε]
  have first := dist_triangle x (x.truncate R) y
  have last := dist_triangle_right (x.truncate R) y (y.truncate R)
  linarith only [first,last,close,cut_error x a (v a) R,cut_error y a (v a) R,
    left a ha,right a ha,tail]

/-- It suffices to extend the same finite set by one point at
a time. The extension may change when the extra point changes. -/
theorem interpolate_one_more (v : OnePoint K → M.Filtration) {U : Set (OnePoint K)}
    (sub : (S : Set (OnePoint K)) ⊆ U) {a : OnePoint K} (ha : a ∈ S)
    (tail : dist (v a) ((v a).truncate R) ≤ ε) (large : 8 * R * D ≤ S.card * ε ^ 2)
    (extend : ∀ t ∈ U, ∃ x : BundleFiltration M, x.HasFiniteDegreeSteps ∧
      x.quotientDegree ≤ D ∧ (∀ s ∈ S, dist (x.map (fibre s)) (v s) ≤ ε) ∧
      dist (x.map (fibre t)) (v t) ≤ ε) :
    ∃ x : BundleFiltration M, x.HasFiniteDegreeSteps ∧ x.quotientDegree ≤ D ∧
      ∀ s ∈ U, dist (x.map (fibre s)) (v s) ≤ 10 * ε := by
  obtain ⟨x,hx,dx,left,_⟩ := extend a (sub ha)
  refine ⟨x,hx,dx,fun t ht => ?_⟩
  obtain ⟨y,hy,dy,right,fit⟩ := extend t ht
  have near := (RealFiltration.dist_map_le (fibre t) x y).trans
    (interpolant_diameter hx hy dx dy left right ha tail large)
  linarith only [near,fit,dist_triangle (x.map (fibre t)) (y.map (fibre t)) (v t)]

/-- Arbitrarily good fits on every finite sample give arbitrarily
good uniform fits on the entire prescribed infinite set. -/
theorem finite_to_uniform (v : OnePoint K → M.Filtration) {U : Set (OnePoint K)}
    (inf : U.Infinite) (ep : 0 < ε)
    (fits : ∀ B : Finset (OnePoint K), (B : Set (OnePoint K)) ⊆ U →
      ∃ x : BundleFiltration M, x.HasFiniteDegreeSteps ∧ x.quotientDegree ≤ D ∧
        ∀ s ∈ B, dist (x.map (fibre s)) (v s) ≤ ε) :
    ∃ x : BundleFiltration M, x.HasFiniteDegreeSteps ∧ x.quotientDegree ≤ D ∧
      ∀ s ∈ U, dist (x.map (fibre s)) (v s) ≤ 10 * ε := by
  classical
  obtain ⟨a,ha⟩ := inf.nonempty
  obtain ⟨R,tail⟩ := (Metric.tendsto_nhds.mp (v a).tendsto_truncate ε ep).exists
  obtain ⟨m,hm⟩ := exists_nat_gt (8 * (R:ℝ) * D / ε ^ 2)
  obtain ⟨T,sub,size⟩ := inf.exists_subset_card_eq m
  have card : (m:ℝ) ≤ (insert a T).card := by
    exact_mod_cast size ▸ Finset.card_le_card (Finset.subset_insert a T)
  have inside : (↑(insert a T) : Set (OnePoint K)) ⊆ U := by
    rw [Finset.coe_insert]
    exact Set.insert_subset ha sub
  rw [dist_comm] at tail
  refine interpolate_one_more v inside (Finset.mem_insert_self ..) tail.le
    ?_ ?_
  · push_cast
    exact ((div_lt_iff₀ (sq_pos_of_pos ep)).mp (hm.trans_le card)).le
  intro t ht
  obtain ⟨x,hx,dx,left⟩ := fits (insert t (insert a T)) (by
    rw [Finset.coe_insert]
    exact Set.insert_subset ht inside)
  exact ⟨x,hx,dx,fun s hs => left s (Finset.mem_insert_of_mem hs),left t (Finset.mem_insert_self ..)⟩

end JetGeometry
