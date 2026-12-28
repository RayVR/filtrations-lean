import JointPresentation

/-!
# Restrictions on small sets of source coordinates

A presentation near the supremum can satisfy both tests.
Every target vector has a lift that avoids any k coordinates.
Every source vector on at most m coordinates maps to zero.
The size of the source is unrestricted.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter
  Topology Discrete GaussianModel AdelicModel
open Tensor (mass mass_nonneg)
open scoped House

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : AdelicModel F} {S : A.M.Sub ι} {l : ι → ℝ}

private theorem denominator_error {a b d ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (large : a * d < ε * b) :
    (Real.log (a+b) - Real.log b) * d < ε := by
  rw [← Real.log_div (by positivity) hb.ne']
  have bound := Real.log_le_sub_one_of_pos (show 0 < (a+b)/b by positivity)
  refine (mul_le_mul_of_nonneg_right bound hd).trans_lt ?_
  rw [add_div,div_self hb.ne',add_sub_cancel_right,div_mul_eq_mul_div]
  exact (div_lt_iff₀ hb).mpr large

private theorem near_denominator (A : AdelicModel F) {S : A.M.Sub ι}
    (hs : IsDefinableFrom A.steps S) (l : ι → ℝ) (N : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ P : A.Presentation S, P.FitsIn l ∧ N < (P.q : ℝ) ∧ A.boxDeg l S < P.deg + ε := by
  have := nonempty_fitsIn (𝒜 := A) hs l
  have h : A.boxDeg l S - ε < A.boxDeg l S := sub_lt_self _ he
  unfold boxDeg at h
  obtain ⟨⟨Q,fit⟩,near⟩ := exists_lt_of_lt_ciSup h
  obtain ⟨n,hn⟩ := exists_nat_gt (N / Q.q)
  obtain ⟨R,hr,eq,le⟩ := fit.exists_expand n.succPNat
  refine ⟨R,hr,?_,(sub_lt_iff_lt_add.mp near).trans_le (add_le_add le le_rfl)⟩
  have big := (div_lt_iff₀ (by positivity : 0 < (Q.q : ℝ))).mp hn
  rw [eq]
  simp only [PNat.mul_coe,Nat.cast_mul,Nat.succPNat_coe,Nat.cast_succ]
  linarith only [big,(by positivity : 0 < (Q.q : ℝ))]

private theorem small_error (P Q : A.Presentation S) {δ : ℝ} (pos : 0 < δ)
    (big : (P.q : ℝ) * dim S / δ < Q.q) :
    (Real.log (P.q + Q.q : ℝ) - Real.log (Q.q : ℝ)) * dim S < δ := by
  refine denominator_error (by positivity) (by positivity) (CompleteMetricLattice.val_nonneg _) ?_
  rw [mul_comm δ]
  exact (div_lt_iff₀ pos).mp big

/-- A single presentation works for every deletion. The
denominator can exceed any prescribed bound. -/
theorem deletion_approximation (A : AdelicModel F) {S : A.M.Sub ι}
    (hs : IsDefinableFrom A.steps S) (l : ι → ℝ) (k : ℕ) (N : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ P : A.Presentation S, P.FitsIn l ∧ SurvivesDeletion P k ∧ N < (P.q : ℝ) ∧
      A.boxDeg l S < P.deg + ε := by
  induction k generalizing ε with
  | zero =>
    obtain ⟨P,hp,big,near⟩ := near_denominator A hs l N pos
    exact ⟨P,hp,no_deletion P,big,near⟩
  | succ k ih =>
    have third : 0 < ε/3 := by positivity
    obtain ⟨P,hp,del,_,near⟩ := ih third
    obtain ⟨Q,hq,big,close⟩ :=
      near_denominator A hs l (max N (P.q * dim S / (ε/3))) third
    have small := small_error P Q third ((le_max_right _ _).trans_lt big)
    obtain ⟨R,T,hr,ht,den,rd,_,_,law⟩ := joint_presentation hp hq del
    refine ⟨R,hr,rd,?_,by linarith only [near,close,small,law,ht.le_boxDeg]⟩
    rw [den]
    push_cast
    exact ((le_max_left _ _).trans_lt big).trans (lt_add_of_pos_left _ (by positivity))

/-- One presentation preserves the image after all deletions
of size at most k. All source vectors with support of size at
most m map to zero. Neither operation changes the box radii. -/
theorem two_sided_approximation (A : AdelicModel F) {S : A.M.Sub ι}
    (hs : IsDefinableFrom A.steps S) (l : ι → ℝ) (k m : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ P : A.Presentation S, P.FitsIn l ∧ SurvivesDeletion P k ∧ VanishesOnSupports P m ∧
      A.boxDeg l S < P.deg + ε := by
  induction m generalizing ε with
  | zero =>
    obtain ⟨P,hp,del,_,near⟩ := deletion_approximation A hs l k 0 pos
    exact ⟨P,hp,del,empty_support P,near⟩
  | succ m ih =>
    have third : 0 < ε/3 := by positivity
    obtain ⟨P,hp,del,supp,near⟩ := ih third
    obtain ⟨Q,hq,qd,big,close⟩ := deletion_approximation A hs l k (P.q * dim S / (ε/3)) third
    have small := small_error P Q third big
    obtain ⟨R,T,hr,ht,_,_,td,ts,law⟩ := joint_presentation hp hq del
    exact ⟨T,ht,td qd,ts m supp,by linarith only [near,close,small,law,hr.le_boxDeg]⟩

/-- The supremum over presentations with both restrictions
is the ordinary box degree. -/
theorem deletion_degree (A : AdelicModel F) {S : A.M.Sub ι}
    (hs : IsDefinableFrom A.steps S) (l : ι → ℝ) (k m : ℕ) :
    A.boxDeg l S = ⨆ P : {P : A.Presentation S //
      P.FitsIn l ∧ SurvivesDeletion P k ∧ VanishesOnSupports P m}, P.val.deg := by
  let D := {P : A.Presentation S // P.FitsIn l ∧ SurvivesDeletion P k ∧ VanishesOnSupports P m}
  have upper (P : D) : P.val.deg ≤ A.boxDeg l S := P.property.1.le_boxDeg
  obtain ⟨P,hp,hk,hm,_⟩ := two_sided_approximation A hs l k m zero_lt_one
  have : Nonempty D := ⟨P,hp,hk,hm⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε pos => ?_) (ciSup_le upper)
  obtain ⟨Q,hq,hk,hm,le⟩ := two_sided_approximation A hs l k m pos
  exact le.le.trans (add_le_add_left (le_ciSup (f := fun P : D => P.val.deg)
    ⟨_,Set.forall_mem_range.mpr upper⟩ ⟨Q,hq,hk,hm⟩) _)

end JetGeometry
