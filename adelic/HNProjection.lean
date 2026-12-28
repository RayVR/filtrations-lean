import BundleProjection

/-!
# Projection commutes with the Harder–Narasimhan construction

The mean of the output is the sum of the input means. Monotonicity
then gives equal projections for comparable input data with equal
means. A common lower bound gives the general case.
-/

noncomputable section
open RealFiltration ParabolicBundle RankModule LimitBundleFiltration WeightCone
  CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {I : Type} [Fintype I] (ν : I ↪ OnePoint K)
local notation "W" => Ultrapower M.Filtration

private theorem hn_rep {z : I → W} {w : I → ℕ → M.Filtration} {R : I → ℕ → ℕ}
    (model : ∀ i, IsIntegralApproximation (scale W) (z i) (w i) (R i)) :
    Represents (fun k => (scale W k)⁻¹ • harderNarasimhanFiltration ν (w · k))
      (hnFiltration ν z) := by
  obtain ⟨η,h,g⟩ := exists_isGradientOn_parabolicDegree ν (z := z) model
  rw [hnFiltration,g.gradientOn_eq]
  exact h.represents

theorem hn_mean (z : I → W) :
    (hnFiltration ν z).mean = ∑ i, (z i).mean := by
  choose w R model using fun i => exists_isIntegralApproximation (z i)
  refine tendsto_nhds_unique (hn_rep ν (z := z) model).tendsto_mean
    ((tendsto_finsetSum .univ fun i _ => (model i).represents.tendsto_mean).congr
      (fun k => ?_))
  have a := mean_fibre_harderNarasimhanFiltration (ν := ν) (z := fun i => w i k)
    (fun i => (model i).hasIntegerJumps k) OnePoint.infty
  rw [BundleFiltration.fibre,RealFiltration.mean_map] at a
  simp only [RealFiltration.mean_smul,a,Finset.mul_sum]

private theorem stage_hn_mono {z z' : I → M.Filtration} {R : I → ℕ}
    (h : ∀ i, HasIntegerJumps (z i) (R i)) (h' : ∀ i, HasIntegerJumps (z' i) (R i))
    (le : ∀ i, z i ≤ z' i) :
    harderNarasimhanFiltration ν z ≤ harderNarasimhanFiltration ν z' := by
  rw [harderNarasimhanFiltration_eq h,harderNarasimhanFiltration_eq h']
  exact fun _ => Subbundle.span_mono (parabolicSections_mono fun i _ => le i _)

theorem hn_mono {z z' : I → W} (le : ∀ i, z i ≤ z' i) :
    hnFiltration ν z ≤ hnFiltration ν z' := by
  choose w R h using fun i => exists_isIntegralApproximation (z i)
  choose w' R' h' using fun i => exists_isIntegralApproximation (z' i)
  let N i k := max (R i k) (R' i k)
  have right (i : I) : IsIntegralApproximation (scale W) (z' i) (w' i) (N i) :=
    ⟨fun k => ((h' i).hasIntegerJumps k).mono (le_max_right _ _), (h' i).represents⟩
  have left (i : I) : IsIntegralApproximation (scale W) (z i)
      (fun k => w i k ⊓ w' i k) (N i) := by
    refine ⟨fun k => (((h i).hasIntegerJumps k).mono (le_max_left _ _)).inf
      ((right i).hasIntegerJumps k),?_⟩
    have pair := (h i).represents.inf (h' i).represents
    change Represents _ (z i ⊓ z' i) at pair
    rw [inf_eq_left.mpr (le i)] at pair
    simpa only [RealFiltration.smul_inf] using! pair
  exact (hn_rep ν left).le (hn_rep ν right) fun k =>
    RealFiltration.smul_le_smul_of_le _ (stage_hn_mono ν
      (fun i => (left i).hasIntegerJumps k) (fun i => (right i).hasIntegerJumps k)
      (fun _ => inf_le_right))

/-- Projection can take place before or after assembly at the marks.
No bound on the jumps or on the loss of norm is required. -/
theorem boundedPart_hn (z : I → W) :
    boundedPart (hnFiltration ν z) = hnFiltration ν (fun i => boundedPart (z i)) := by
  let b i := z i ⊓ boundedPart (z i)
  have eq (i : I) : boundedPart (b i) = boundedPart (z i) := by
    simp only [b,boundedPart_inf,boundedPart_fixed,inf_idem]
  have m : (hnFiltration ν b).mean = (hnFiltration ν (fun i => boundedPart (z i))).mean := by
    rw [hn_mean,hn_mean]
    exact Finset.sum_congr rfl fun i _ => (mean_boundedPart (b i)).symm.trans
      (congrArg CatZeroCone.Ultralimit.mean (eq i))
  have first := ordered_mean (hn_mono (z := b) (z' := z) ν fun _ => inf_le_left)
    (m.trans (by simp only [hn_mean,mean_boundedPart]))
  have second := ordered_mean (hn_mono ν fun i =>
    show b i ≤ boundedPart (z i) from inf_le_right) m
  exact (first.symm.trans second).trans (fixed_hn ν fun i => boundedPart_fixed (z i))

end JetGeometry
