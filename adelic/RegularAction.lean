import RelabelHeight
import HNProduct
import PairingProduct

/-!
# Act on the regular component alone

An equivalence that commutes with truncations preserves
the regular component. Its action there extends by the
identity on the singular component. Both the marked norm
and the scaled local pairings respect this product.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
local notation "act" => (fun f : ℕ → X.M.Hom X.M => Ultralimit.map
  (𝒰 := hyperfilter ℕ) (fun k => RealFiltration.map
    (ValuedModule.Reduction.subspaceHom (ι := Unit) (ValuedModule.Hom.toReduction (f k)))))


theorem actions_regular (f : ℕ → X.M.Hom X.M) (x : X) :
    boundedPart (act f x) = act f (boundedPart x) := by
  have cont := (actions_embedding X f).isometry.continuous
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_boundedPart _)
    ((cont.tendsto _).comp (tendsto_boundedPart x)) (.of_forall fun n => ?_)
  refine ((actions_represent f x.represents_out).truncate n).unique
    (actions_represent f (x.represents_out.truncate n)) fun k => RealFiltration.ext fun a => ?_
  let u := (f k).subspaceHom (ι := Unit)
  simp only [step_truncate,step_map]
  split_ifs
  exacts [u.map_top'.symm,rfl,u.map_bot'.symm]

variable (e : X ≃ X) (pres : ∀ x : X, boundedPart (e x) = e (boundedPart x))

include pres in
theorem inverse_regular (x : X) : boundedPart (e.symm x) = e.symm (boundedPart x) := by
  apply e.injective
  rw [← pres,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

include pres in
private theorem undo_regular (x : X) :
    e.symm (boundedPart (e (boundedPart x) ∔ singularPart x)) ∔
      singularPart (e (boundedPart x) ∔ singularPart x) = x := by
  obtain ⟨a,b⟩ := parts_onto (by rw [pres,boundedPart_fixed] :
    boundedPart (e (boundedPart x)) = e (boundedPart x)) (boundedPart_singularPart x)
  rw [a,b,Equiv.symm_apply_apply,← parts_sum]

def regularAction : X ≃ X where
  toFun x := e (boundedPart x) ∔ singularPart x
  invFun x := e.symm (boundedPart x) ∔ singularPart x
  left_inv := undo_regular e pres
  right_inv := undo_regular e.symm (inverse_regular e pres)

include pres in
theorem regular_coordinates (x : X) :
    boundedPart (regularAction e pres x) = e (boundedPart x) ∧
    singularPart (regularAction e pres x) = singularPart x :=
  parts_onto ((pres _).trans (congrArg e (boundedPart_fixed x))) (boundedPart_singularPart x)

theorem regular_fixed {x : X} (fix : e x = x) : regularAction e pres x = x := by
  change e (boundedPart x) ∔ singularPart x = x
  rw [← pres,fix,← parts_sum]

theorem regular_value {x : X} (reg : boundedPart x = x) : regularAction e pres x = e x := by
  have zero := singularPart_boundedPart x
  rw [reg] at zero
  change e (boundedPart x) ∔ singularPart x = e x
  rw [reg,zero,coneAdd_zero]

theorem regular_marked
    (mark : ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X),
      ‖hnFiltration ν (e ∘ z)‖ = ‖hnFiltration ν z‖)
    {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X) :
    ‖hnFiltration ν (regularAction e pres ∘ z)‖ = ‖hnFiltration ν z‖ := by
  apply (sq_eq_sq₀ (CatZeroCone.norm_nonneg _) (CatZeroCone.norm_nonneg _)).mp
  have left (x : X) := (regular_coordinates e pres x).1
  have right (x : X) := (regular_coordinates e pres x).2
  rw [parts_norm,parts_norm (hnFiltration ν z)]
  simp only [boundedPart_hn,singularPart_hn,Function.comp_apply,left,right]
  exact congrArg (fun d : ℝ => d ^ 2 + ‖hnFiltration ν (fun i => singularPart (z i))‖ ^ 2)
    (mark ν (fun i => boundedPart (z i)))

theorem regular_pairing (P : FiltrationPairing (X.M.Sub Unit) 1)
    {q : ℕ → ℝ≥0} (positive : ∀ k, 0 < q k)
    (invariant : ∀ y x : X,
      (P.atScales positive).pair (e (boundedPart y)) (e (boundedPart x)) =
        (P.atScales positive).pair (boundedPart y) (boundedPart x)) (y x : X) :
    (P.atScales positive).pair (regularAction e pres y) (regularAction e pres x) =
      (P.atScales positive).pair y x := by
  rw [local_pairing_product,local_pairing_product P positive y x,
    (regular_coordinates e pres y).1,(regular_coordinates e pres x).1,
    (regular_coordinates e pres y).2,(regular_coordinates e pres x).2,invariant]

end JetGeometry
