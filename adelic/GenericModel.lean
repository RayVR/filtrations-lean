import MarkedProducts

/-!
# Reconstruction of the generic module

The ranks at one prime, at every depth, suffice.
An arbitrary assignment to the marked subspaces need
not preserve formulas. Equality of all product tests
ensures that the assignment extends to an isometry.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J : Type} [Fintype I] [Fintype J]

variable (B : AdelicModel F) {U : A.M.Sub J} {V : B.M.Sub J}
local notation "L'" => (LocalLattices.toIntegralStructure (B.lattices v))
local notation "u(" k ")" => (reduction L k)
local notation "u'(" k ")" => (reduction L' k)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)

def PreservesMarks (f : A.M.Hom B.M) : Prop :=
  ∀ x : Mark, f.app (mark A x) = mark B x

theorem dense_marks (I : Type) [Fintype I] :
    DenseRange (fun w : PPFormula F Mark I =>
      w.eval (RingHom.id F) (N := A.M) (mark A)) := by
  refine (A.dense I).mono ?_
  intro X h
  exact PPFormula.exists_eval_eq (R := F) (N := A.M) (U := mark A)
    (by rw [A.steps_union_bot_top]; exact subset_rfl) h

variable {A B v}

theorem marks_unique {f g : A.M.Hom B.M} (hf : PreservesMarks A B f)
    (hg : PreservesMarks A B g) : f = g := by
  refine Hom.ext fun I _ X => (dense_marks A I).induction_on X
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  have h : (fun p => f.app (mark A p)) = fun p => g.app (mark A p) :=
    funext fun p => (hf p).trans (hg p).symm
  exact (f.app_eval (RingHom.id F) w (mark A)).trans
    ((congrArg (fun U => w.eval (RingHom.id F) U) h).trans
      (g.app_eval (RingHom.id F) w (mark A)).symm)

theorem marks_inverse {f : A.M.Hom B.M} {g : B.M.Hom A.M}
    (hf : PreservesMarks A B f) (hg : PreservesMarks B A g)
    (X : A.M.Sub I) : g.app (f.app X) = X := by
  refine (dense_marks A I).induction_on X (isClosed_eq (by fun_prop) continuous_id) ?_
  intro w
  have e := f.app_eval (RingHom.id F) w (mark A)
  have k := g.app_eval (RingHom.id F) w (mark B)
  rw [show (fun p => f.app (mark A p)) = mark B from funext hf] at e
  rw [show (fun p => g.app (mark B p)) = mark A from funext hg] at k
  exact (congrArg (fun Y => g.app Y) e).trans k

theorem ProductRanks.extension (h : ProductRanks A v B) :
    ∃! f : A.M.Hom B.M, PreservesMarks A B f := by
  let φ {I : Type} [Fintype I] (w : PPFormula F Mark I) :=
    w.eval (RingHom.id F) (N := A.M) (mark A)
  let ψ {I : Type} [Fintype I] (w : PPFormula F Mark I) :=
    w.eval (RingHom.id F) (N := B.M) (mark B)
  have dims {I : Type} [Fintype I] (w : PPFormula F Mark I) :
      dim (ψ w) = dim (φ w) := by
    simp only [φ,ψ,PPFormula.eval,dim_map_infKer,← Matrix.fromRows_map]
    exact congrArg₂ (· - ·) (ProductRanks.generic h w.label w.rows)
      (ProductRanks.generic h w.label w.eqn)
  obtain ⟨r,commutes,agree⟩ := exists_extension_of_denseRange (φ := φ) (ψ := ψ)
    (RingHom.id F) (dense_marks A) (PPFormula.eval_infComap · · · _ (mark A))
    (PPFormula.eval_infComap · · · _ (mark B))
    (fun w w' => congrArg₂ (· - ·) (dims w) (dims w'))
  let f : A.M.Hom B.M := ⟨r,fun X t Y => commutes X t Y⟩
  have hf : PreservesMarks A B f := by
    intro p
    have box (C : AdelicModel F) :
        (PPFormula.box (fun _ : Unit => p)).eval (RingHom.id F) (mark C) = mark C p := by
      rw [PPFormula.eval_box,Sub.box_unit]
    exact (congrArg (fun X => f.app X) (box A).symm).trans
      ((agree (.box fun _ : Unit => p)).trans (box B))
  exact ⟨f,hf,fun _ e => marks_unique e hf⟩

end HeightGeometry.Tower
