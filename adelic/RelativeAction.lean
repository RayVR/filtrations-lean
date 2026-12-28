import PrimeWeights

/-!
# Relative changes of variables

If two actions preserve the marked norms, all fixed
reductions and the local pairings, passage from the first
output to the second preserves the same data.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit ParabolicBundle
  LimitBundleFiltration FiltrationCone ModP Filter Topology ValuedModule RankModule RealFiltration
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

theorem relative_prime_data {P : ℕ → X} {e f : X ≃ X}
    (left : PreservesPrimeData X P e) (right : PreservesPrimeData X P f) :
    PreservesPrimeData X P (e.symm.trans f) := by
  obtain ⟨o,l,_,mk,pr,red,depth,sing,scale⟩ := left
  obtain ⟨o',l',_,mk',pr',red',depth',sing',scale'⟩ := right
  let u := e.symm.trans f
  have transform (x : X) : u x = f (e.symm x) := rfl
  have marks {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X) :
      ‖hnFiltration ν (u ∘ z)‖ = ‖hnFiltration ν z‖ := by
    have eq : e ∘ (e.symm ∘ z) = z := funext fun _ => e.apply_symm_apply _
    exact (mk' ν (e.symm ∘ z)).trans ((mk ν (e.symm ∘ z)).symm.trans (by rw [eq]))
  have iso : IsConeEmbedding u := by
    apply weights_from_norms (p := Function.Embedding.refl (OnePoint F))
      (q := Function.Embedding.refl (OnePoint F))
    intro I _ ν z
    exact congrArg (· ^ 2) (marks ν z)
  refine ⟨?_,?_,iso,marks,?_,?_,?_,?_,?_⟩
  · intro y
    rw [transform,e.symm_apply_eq.mpr (o y).symm,o']
  · intro x mem
    rw [transform,e.symm_apply_eq.mpr (l x mem).symm,l' x mem]
  · intro y x v
    rw [transform,transform,pr',← pr (e.symm y) (e.symm x),Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  · intro v x
    rw [transform,red',← red v (e.symm x),Equiv.apply_symm_apply]
  · intro v n r x
    exact (depth' v n _).trans ((depth v n (e.symm x)).symm.trans (by rw [Equiv.apply_symm_apply]))
  · intro x
    rw [transform,sing',← sing (e.symm x),Equiv.apply_symm_apply]
  intro v q pos large y x
  rw [transform,transform,scale' v pos large,← scale v pos large (e.symm y) (e.symm x),
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end JetGeometry
