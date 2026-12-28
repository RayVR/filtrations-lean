import SplitAction
import Height

/-!
# A change of local permutation at each stage preserves height

The permutation can vary without a common bound on its support.
It still preserves the degree cost of each approximating flag.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)
local notation "act" => (fun f : ℕ → X.M.Hom X.M => Ultralimit.map
  (𝒰 := hyperfilter ℕ) (fun k => RealFiltration.map
    (ValuedModule.Reduction.subspaceHom (ι := Unit) (ValuedModule.Hom.toReduction (f k)))))
local notation "localAt" => (fun (g : ℕ → LocalPerm) (k : ℕ) =>
  GaussianModel.action X.toGaussianModel (Symmetry.ofLocalPerm (g k)))

theorem actions_embedding (f : ℕ → X.M.Hom X.M) : IsConeEmbedding (act f : X → X) := by
  apply weights_from_norms (p := Function.Embedding.refl (OnePoint F))
    (q := Function.Embedding.refl (OnePoint F))
  intro I _ e z
  exact congrArg (· ^ 2) (actions_marked f e z)

variable (g : ℕ → LocalPerm)

private theorem undo_relabel : Function.LeftInverse (act (localAt g⁻¹)) (act (localAt g)) := by
  intro x
  have hx := actions_represent (localAt g) x.represents_out
  refine (actions_represent (localAt g⁻¹) hx).unique x.represents_out fun k => ?_
  exact inv_smul_smul (g k) (x.out k)

/-- An invertible change on the whole weight cone. -/
def relabelEquiv : X ≃ X where
  toFun := act (localAt g)
  invFun := act (localAt g⁻¹)
  left_inv := undo_relabel X g
  right_inv := by simpa [Function.RightInverse] using undo_relabel X g⁻¹

theorem relabel_represents {w : ℕ → X.M.Filtration} {x : X} (hw : Represents w x) :
    Represents (fun k => g k • w k) (relabelEquiv X g x) :=
  actions_represent (localAt g) hw

theorem relabel_continuous : Continuous (relabelEquiv X g) :=
  (actions_embedding X (localAt g)).isometry.continuous

private theorem relabel_height_mem {y : X} {c : ℝ} (mem : (y,c) ∈ heightWitnesses X) :
    (relabelEquiv X g y,c) ∈ heightWitnesses X := by
  obtain ⟨R,w,h,low⟩ := mem
  have rep : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • g k • w k)
      (relabelEquiv X g y) :=
    (relabel_represents X g h.represents).congr (.of_forall fun k =>
      smul_comm (g k) (k.factorial : ℝ≥0)⁻¹ (w k))
  have approx : IsDefinableApproximation R (relabelEquiv X g y) fun k => g k • w k :=
    ⟨⟨fun k => (h.hasIntegerJumps k).map (localAt g k).subspaceHom,rep⟩,
      fun k a => X.isDefinableFrom_smul (g k) (h.stepsIn k a)⟩
  exact ⟨R,_,approx,by simpa only [X.height_localPerm_smul] using low⟩

private theorem relabel_closed {p : X × ℝ} (hp : p ∈ closure (heightWitnesses X)) :
    (relabelEquiv X g p.1,p.2) ∈ closure (heightWitnesses X) := by
  let f (u : X × ℝ) := (relabelEquiv X g u.1,u.2)
  have cont : Continuous f := (relabel_continuous X g |>.comp continuous_fst).prodMk continuous_snd
  have maps : Set.MapsTo f (heightWitnesses X) (heightWitnesses X) := by
    rintro ⟨y,c⟩ mem
    exact relabel_height_mem X g mem
  exact maps.closure cont hp

private theorem relabel_height_le {x : X} {b : ℝ} (hx : HeightLE x b) :
    HeightLE (relabelEquiv X g x) b := by
  rw [HeightGeometry.height_iff_closure] at hx ⊢
  exact relabel_closed X g (p := (x,b)) hx

theorem relabel_height (x : X) (b : ℝ) :
    HeightLE (relabelEquiv X g x) b ↔ HeightLE x b := by
  refine ⟨fun hx => ?_,relabel_height_le X g⟩
  have back : HeightLE ((relabelEquiv X g).symm (relabelEquiv X g x)) b :=
    relabel_height_le X g⁻¹ hx
  rwa [Equiv.symm_apply_apply] at back

end JetGeometry
