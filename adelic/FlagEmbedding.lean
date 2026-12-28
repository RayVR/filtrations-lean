import FlagBlock

/-!
# Simultaneous flag geometry over different fields

Fix the model over K from a single invariant mean. For
each finite field k the real weighted flags of every
finite dimensional k-space occur in that same model.
The map is linear on apartments in the sense of cone
addition. Its distance, norm and all step ranks are fixed.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Module RankModule MetricLattice
  RealFiltration CatZeroCone MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Flags

variable {k V K I : Type} [Field k] [AddCommGroup V] [Module k V] [Field K]
  [Fintype k] [Fintype I]
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)

theorem contains_flags (b₀ : Basis I k V) :
    ∃ p : Flag I k V → (W).M.Filtration, Function.Injective p ∧
    ∀ b : Basis I k V,
      (∀ x y, p (flag b (x+y)) = p (flag b x) ∔ p (flag b y)) ∧
      (∀ (c : ℝ≥0) x, p (flag b (c • x)) = c • p (flag b x)) ∧
      (∀ x a, dim ((p (flag b x)).step a) =
        (gaussianReal 0 (square x k)).real (Set.Ici a)) ∧
      (∀ x y, dist (p (flag b x)) (p (flag b y)) ^ 2 =
        (∑ i : I, (x i - y i)^2) * Real.log (Fintype.card k)) := by
  obtain ⟨S,u,⟨e⟩⟩ := choose_block k I
  let α : Pattern S ≃ (V →ₗ[k] k) :=
    (Equiv.piCongrRight e).trans ((b₀.reindex u).constr k).toEquiv
  let p := point e α (W)
  have exactNorm := law_from_mean lim sym
  refine ⟨p ∘ reindex u, (point_injective e α (W) exactNorm).comp (reindex_injective u),
    fun b => ⟨?_, ?_⟩⟩
  · intro x y
    simp only [Function.comp_apply,reindex_flag,p]
    exact point_add e α (W) (b.reindex u) (x ∘ u.symm) (y ∘ u.symm)
  refine ⟨?_,?_,?_⟩
  · intro c x
    simp only [Function.comp_apply,reindex_flag,p]
    exact point_scale e α (W) (b.reindex u) c (x ∘ u.symm)
  · intro x a
    simp only [Function.comp_apply,reindex_flag,p,point,profile_flag,Edge.model_law _ _ lim sym]
    have sq : (⟨siteVariance (weights (x ∘ u.symm)), siteVariance_nonneg⟩ : ℝ≥0) =
        square x k := by
      apply NNReal.eq
      change siteVariance _ = (∑ i, x i ^ 2) * _
      rw [weights_var (symbol_card e)]
      simp only [Function.comp_apply]
      rw [u.symm.sum_comp (fun i => x i ^ 2)]
    rw [sq]
  intro x y
  simp only [Function.comp_apply,reindex_flag,p,point_dist_sq e α (W) exactNorm]
  rw [u.symm.sum_comp (fun i => (x i - y i)^2)]

end HeightGeometry.Flags
