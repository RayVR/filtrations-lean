import IndependentSplit
import CopyWeights
import HeightOrbit

/-!
# Symmetries that fix all original filtrations

The relabeling sends the prescribed weights into one copy.
A change of scale in the other copy fixes them there.
Undo the relabeling to obtain the required symmetry.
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
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "oddMap" => (act (fun _ => R))

variable {A C D : X.M.Sub Unit} (h : IsCompl A D) (P : ℕ → X)
  (g : ℕ → LocalPerm) (t : ℕ → F) (ht : ∀ k, t k ≠ 0)
local notation "ρ" => (relabelEquiv X g)
local notation "T" => (splitEquiv h t ht)
local notation "Φ" => (Equiv.trans ρ (Equiv.trans T (Equiv.symm ρ)))

theorem conjugate_marked {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X) :
    ‖hnFiltration ν (Φ ∘ z)‖ = ‖hnFiltration ν z‖ := by
  calc
    _ = ‖hnFiltration ν (T ∘ ρ ∘ z)‖ := actions_marked (localAt g⁻¹) ν (T ∘ ρ ∘ z)
    _ = ‖hnFiltration ν (ρ ∘ z)‖ :=
      actions_marked (fun k => splitScale h (t k) (ht k)) ν (ρ ∘ z)
    _ = _ := actions_marked (localAt g) ν z

theorem fixed_weights
    (fix : ∀ (a : F) (ha : a ≠ 0) (S : X.M.Sub Unit),
      (splitScale h a ha).app ((R).app S) = (R).app S)
    (const : ∀ y : X.M.Filtration, ρ (ofConst _ y) = oddMap (ofConst _ y))
    (marked : ∀ i, ρ (P i) = oddMap (P i)) :
    let e := Φ
    (∀ y : X.M.Filtration, e (ofConst _ y) = ofConst _ y) ∧
      (∀ x ∈ closure (Set.range P), e x = x) ∧ IsConeEmbedding e ∧
      (∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X),
        ‖hnFiltration ν (e ∘ z)‖ = ‖hnFiltration ν z‖) := by
  have mark {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X) :=
    conjugate_marked X h g t ht ν z
  have emb : IsConeEmbedding Φ := by
    apply weights_from_norms (p := Function.Embedding.refl (OnePoint F))
      (q := Function.Embedding.refl (OnePoint F))
    intro I _ e z
    exact congrArg (· ^ 2) (mark e z)
  have keeps (x : X) (eq : ρ x = oddMap x) : Φ x = x := by
    change (ρ).symm (T (ρ x)) = x
    rw [eq,split_fix_copy X h fix,← eq,Equiv.symm_apply_apply]
  refine ⟨fun y => keeps _ (const y),?_,emb,mark⟩
  have subset : Set.range P ⊆ {x | Φ x = x} := by
    rintro _ ⟨i,rfl⟩
    exact keeps _ (marked i)
  exact fun _ mem => closure_minimal subset (isClosed_eq emb.isometry.continuous continuous_id) mem

theorem relabel_inverse_height (x : X) (b : ℝ) :
    HeightLE ((ρ).symm x) b ↔ HeightLE x b :=
  relabel_height X g⁻¹ x b

theorem conjugate_outside (x : X) (far : T x ∉ closure {u : X | ∃ b, HeightLE u b}) :
    Φ ((ρ).symm x) ∉ closure {u : X | ∃ b, HeightLE u b} := by
  have maps : Set.MapsTo ρ {u : X | ∃ b, HeightLE u b} {u : X | ∃ b, HeightLE u b} := by
    rintro y ⟨b,hb⟩
    exact ⟨b,(relabel_height X g _ _).mpr hb⟩
  intro inside
  have bad := maps.closure (relabel_continuous X g) inside
  change ρ ((ρ).symm (T (ρ ((ρ).symm x)))) ∈ _ at bad
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at bad
  exact far bad

theorem conjugate_height (x : X) (b : ℝ) :
    HeightLE (Φ ((ρ).symm x)) b ↔ HeightLE (T x) b := by
  change HeightLE ((ρ).symm (T (ρ ((ρ).symm x)))) b ↔ _
  rw [Equiv.apply_symm_apply,relabel_inverse_height]

end JetGeometry
