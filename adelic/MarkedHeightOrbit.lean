import FixedWeights

/-!
# Marked norms do not determine normalized height

Fix all original filtrations and any prescribed separable
subset of weights. Under symmetries that also preserve every
marked norm, one point of height zero takes every finite
nonnegative height. A further image lies outside the closure
of all weights of finite height.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)

theorem marked_height_orbit (P : ℕ → X) :
    let keeps (e : X ≃ X) := (∀ y : X.M.Filtration, e (ofConst _ y) = ofConst _ y) ∧
      (∀ x ∈ closure (Set.range P), e x = x) ∧ IsConeEmbedding e ∧
      (∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X),
        ‖hnFiltration ν (e ∘ z)‖ = ‖hnFiltration ν z‖)
    ∃ x : X, HeightLE x 0 ∧
      (∀ a : ℝ, 0 ≤ a → ∃ e : X ≃ X, keeps e ∧ ∀ b, HeightLE (e x) b ↔ a ≤ b) ∧
      ∃ e : X ≃ X, keeps e ∧ e x ∉ closure {u : X | ∃ b, HeightLE u b} := by
  obtain ⟨A,C,D,ha,hc,hd,g,ne,h,fix,_⟩ := independent_split X
  obtain ⟨r,original,marked⟩ := copy_weights X 1 P
  let x : X := ofConst (hyperfilter ℕ) (indicator C)
  have zero : HeightLE x 0 := indicator_zero_height hc
  refine ⟨(relabelEquiv X r).symm x,(relabel_inverse_height X r x 0).mpr zero,?_,?_⟩
  · intro a pos
    obtain ⟨t,ht,_,cost⟩ := every_split_height ha hc hd h g ne pos
    refine ⟨_,fixed_weights X h P r t ht fix original marked,fun b => ?_⟩
    exact (conjugate_height X h r t ht x b).trans (cost b)
  obtain ⟨t,ht,_,far⟩ := unbounded_split_height ha hc hd h g ne
  exact ⟨_,fixed_weights X h P r t ht fix original marked,conjugate_outside X h r t ht x far⟩

end JetGeometry
