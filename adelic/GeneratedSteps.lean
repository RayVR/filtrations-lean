import ModelSweep

/-!
# The marked steps determine all maps out of the model

The zero profile supplies both endpoints. The formulas
in the marked steps have dense range in each power.
-/

noncomputable section
open MeasureTheory Discrete Discrete.PartitionProfile ValuedModule Gaussian
  MetricLattice RankModule Matrix Set

namespace HeightGeometry.Windows
variable {K : Type} [Field K]
  (J : GaussianLogVolume K) (J' : GaussianLogVolume K)

theorem constants (t : ℝ) :
    J.stepInClosure (0,-t) = if t ≤ 0 then ⊤ else ⊥ := by
  have e := congrArg (fun F : J.model.M.Filtration => F.step t) J.model.filtration_zero
  change J.stepInClosure (J.normalizingFactor • (0:PartitionProfile),-t) =
    (0 : J.model.M.Filtration).step t at e
  rw [smul_zero,RealFiltration.step_zero] at e
  exact e

theorem among_steps : J.model.steps ∪ {⊥, ⊤} ⊆ range J.stepInClosure := by
  rw [J.steps_model]
  refine union_subset subset_rfl ?_
  rintro X (e|e)
  · have h := constants J 1
    rw [ite_eq_right (by norm_num : ¬ (1:ℝ) ≤ 0)] at h
    exact ⟨_,h.trans (Eq.symm e)⟩
  have h := constants J 0
  rw [ite_eq_left le_rfl] at h
  exact ⟨_,h.trans (Eq.symm e)⟩

theorem dense_steps (I : Type) [Fintype I] :
    DenseRange (fun w : PPFormula K Label I =>
      w.eval (RingHom.id K) (N := J.model.M) J.stepInClosure) := by
  refine (J.dense_isDefinableFrom I).mono ?_
  intro X h
  exact PPFormula.exists_eval_eq (R := K) (N := J.model.M) (among_steps J) h

theorem hom_unique {M : RankModule K} {f g : J.model.M.Hom M}
    (agree : ∀ p, f.app (J.stepInClosure p) = g.app (J.stepInClosure p)) : f = g := by
  refine Hom.ext fun I _ X => (dense_steps J I).induction_on X
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  exact (f.app_eval (RingHom.id K) w J.stepInClosure).trans
    ((congrArg (fun U => w.eval (RingHom.id K) U) (funext agree)).trans
      (g.app_eval (RingHom.id K) w J.stepInClosure).symm)

end HeightGeometry.Windows
