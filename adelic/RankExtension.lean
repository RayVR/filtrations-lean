import GeneratedSteps

/-!
# Extending an assignment of the marked steps

Preservation of the ranks of all finite column images
gives equality on formulas, then a unique isometry of the
generated geometry. The target can be a larger rank module.
-/

noncomputable section
open MeasureTheory Discrete Discrete.PartitionProfile ValuedModule Gaussian
  MetricLattice RankModule Matrix Set

namespace HeightGeometry.Windows
variable {K : Type} [Field K]
  (J : GaussianLogVolume K) (J' : GaussianLogVolume K)

variable {N : RankModule K} (U : Label → N.Sub Unit)

/-- The assigned subspaces have all prescribed image dimensions. -/
def Realizes (J : GaussianLogVolume K) {N : RankModule K} (U : Label → N.Sub Unit) : Prop :=
  ∀ {I R : Type} [Fintype I] [Fintype R] (A : Matrix R I K) (p : I → Label),
    dim ((Sub.box (U ∘ p)).map A) = cutRank J A p

theorem extends_steps (h : Realizes J U) :
    ∃! f : J.model.M.Hom N, ∀ p, f.app (J.stepInClosure p) = U p := by
  let φ {I : Type} [Fintype I] (w : PPFormula K Label I) :=
    w.eval (RingHom.id K) (N := J.model.M) J.stepInClosure
  let ψ {I : Type} [Fintype I] (w : PPFormula K Label I) := w.eval (RingHom.id K) U
  have ranks {I R : Type} [Fintype I] [Fintype R] (A : Matrix R I K) (p : I → Label) :
      dim ((Sub.box fun i => U (p i)).map (A.map (RingHom.id K))) =
        dim ((Sub.box (M := J.model.M.toValuedModule) fun i => J.stepInClosure (p i)).map
          (A.map (RingHom.id K))) := by
    have eq : A.map (RingHom.id K) = A := rfl
    rw [eq]
    exact (h A p).trans (J.dim_span_step A p).symm
  have dims {I : Type} [Fintype I] (w : PPFormula K Label I) :
      dim (ψ w) = dim (φ w) := by
    simp only [φ,ψ,PPFormula.eval,dim_map_infKer,← Matrix.fromRows_map]
    exact congrArg₂ (· - ·) (ranks w.rows w.label) (ranks w.eqn w.label)
  obtain ⟨r,commutes,agree⟩ := exists_extension_of_denseRange (φ := φ) (ψ := ψ)
    (RingHom.id K) (dense_steps J) (PPFormula.eval_infComap · · · _ J.stepInClosure)
    (PPFormula.eval_infComap · · · _ U)
    (fun w w' => congrArg₂ (· - ·) (dims w) (dims w'))
  let f : J.model.M.Hom N :=
    ⟨r,fun X t Y => commutes X t Y⟩
  have marks (p : Label) : f.app (J.stepInClosure p) = U p := by
    have box {P : RankModule K} (V : Label → P.Sub Unit) :
        (PPFormula.box (fun _ : Unit => p)).eval (RingHom.id K) V = V p := by
      rw [PPFormula.eval_box,Sub.box_unit]
    exact (congrArg (fun X => f.app X) (box (P := J.model.M) J.stepInClosure).symm).trans
      ((agree (.box fun _ : Unit => p)).trans (box U))
  exact ⟨f,marks,fun _ e => hom_unique J (fun p => (e p).trans (marks p).symm)⟩

end HeightGeometry.Windows
