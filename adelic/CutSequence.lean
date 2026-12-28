import PositiveSection

/-!
# Prescribe the rank of each band

On the interval of positive levels the rank of a step
varies continuously. The same holds for the part of a
fixed subquotient inside that step.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)
open MetricLattice CompleteMetricLattice
local notation "L" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 0))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "F₀(" w "," b ")" => (RealFiltration.step (GaussianModel.filtration X.toGaussianModel w) b)
local notation "parts(" S "," P "," Q ")" => (S ⊓ P ⊔ S ⊓ Q)
variable {C D : X.M.Sub Unit} {w : PartitionProfile} {b : ℝ}
local notation "P(" t ")" => (Reduction.app (Hom.toReduction L) F₀(w,t))
local notation "width(" t ")" => (dim (Reduction.app (Hom.toReduction R) C ⊓ P(t)) - dim (Reduction.app (Hom.toReduction R) (C ⊓ D) ⊓ P(t)))

theorem restricted_rank_mono {K : Type*} [Lattice K] [ValuedLattice K]
    {A B S T : K} (inc : A ≤ B) (sub : S ≤ T) :
    val (B ⊓ S) - val (A ⊓ S) ≤ val (B ⊓ T) - val (A ⊓ T) := by
  have hi : B ⊓ S ⊔ A ⊓ T ≤ B ⊓ T :=
    sup_le (inf_le_inf_left _ sub) (inf_le_inf_right _ inc)
  have lo : B ⊓ S ⊓ (A ⊓ T) ≤ A ⊓ S :=
    le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)
  linarith only [val_mono hi,val_mono lo,val_sup_add_val_inf (B ⊓ S) (A ⊓ T)]

theorem section_width_pos (hit : ¬ (R).app C ⊓ P(b) ≤ (R).app D) :
    0 < width(b) := by
  rw [sub_pos,Hom.app_inf]
  have le : (R).app C ⊓ (R).app D ⊓ P(b) ≤ (R).app C ⊓ P(b) :=
    inf_le_inf_right _ inf_le_left
  by_contra! low
  have same := eq_of_le_of_val_le le low
  exact hit (same.ge.trans (inf_le_left.trans inf_le_right))

theorem width_level (pos : 0 < b) {s : ℝ} (hs : 0 < s) (up : s ≤ width(b)) :
    ∃ t, b ≤ t ∧ width(t) = s := by
  obtain ⟨d,large,small⟩ := ((eventually_ge_atTop b).and
    ((step_rank_tendsto_zero (X.filtration w)).eventually_lt_const hs)).exists
  have low : width(d) ≤ s := by
    have ls : dim ((R).app C ⊓ P(d)) ≤ dim P(d) := dim_mono inf_le_right
    rw [(L).dim_app] at ls
    exact (sub_le_self _ (val_nonneg _)).trans (ls.trans small.le)
  have cont : ContinuousOn (fun t => width(t)) (Set.Icc b d) := by
    intro x hx
    have cut : ContinuousAt (fun t => P(t)) x :=
      (L).continuous_app.continuousAt.comp
        (positive_step_continuous X.toGaussianModel w (pos.trans_le hx.1))
    exact ((continuous_val.continuousAt.comp (continuousAt_const.inf cut)).sub
      (continuous_val.continuousAt.comp (continuousAt_const.inf cut))).continuousWithinAt
  obtain ⟨t,mem,eq⟩ := intermediate_value_Icc' large cont (show s ∈ _ from ⟨low,up⟩)
  exact ⟨t,mem.1,eq⟩

theorem cut_sequence (pos : 0 < b) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (budget : ∀ n, ∑ i ∈ Finset.range n, a i < width(b)) :
    ∃ t : ℕ → ℝ, (∀ n, b ≤ t n) ∧ Monotone t ∧
      ∀ n, width(t n) - width(t (n+1)) = a n := by
  let v (n : ℕ) := width(b) - ∑ i ∈ Finset.range n, a i
  have level (z : Set.range v) : ∃ t, b ≤ t ∧ width(t) = z.val := by
    obtain ⟨_,n,rfl⟩ := z
    change ∃ t, b ≤ t ∧ width(t) = v n
    have hv : 0 < v n := sub_pos.mpr (budget n)
    exact width_level X pos hv (sub_le_self _ (Finset.sum_nonneg fun i _ => ha i))
  choose u hp val_eq using level
  let t (n : ℕ) := u ⟨v n,n,rfl⟩
  have eq (n : ℕ) : width(t n) = v n := val_eq ⟨v n,n,rfl⟩
  have diff (n : ℕ) : width(t n) - width(t (n+1)) = a n := by
    rw [eq,eq]
    unfold v
    rw [Finset.sum_range_succ]
    ring
  refine ⟨t,fun n => hp ⟨v n,n,rfl⟩,monotone_nat_of_le_succ fun n => ?_,diff⟩
  obtain zero|pos' := (ha n).eq_or_lt
  · have same : v n = v (n+1) := by
      unfold v
      rw [Finset.sum_range_succ,← zero,add_zero]
    exact (congrArg u (Subtype.ext same)).le
  by_contra! bad
  have inc : (R).app (C ⊓ D) ≤ (R).app C := (R).isLax.monotone inf_le_left
  have sub : P(t n) ≤ P(t (n+1)) := (L).isLax.monotone ((X.filtration w).antitone_step bad.le)
  exact pos'.not_ge ((diff n).symm.trans_le (sub_nonpos.mpr (restricted_rank_mono inc sub)))

end JetGeometry
