import BundleEmbedding
import New.Lift.FiltrationCone.CenteredPoints

/-!
# Propagation from an infinite set of fibres

Suppose a closed set of weights admits nonnegative scalars and
the unmarked Harder–Narasimhan operations. If infinitely many
fibres belong to it, so does every fibre of a point of the
closed cone. This applies to the centered points and to the
points that depend on one random variable.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter FiltrationCone
open Discrete ModP ModP.EntropyCone PartitionProfile Topology
open scoped NNReal

namespace JetGeometry

variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A} {Z : SampleSpace → α}

/-- The unmarked operations suffice even if the target is a mark.
The sample points can avoid that target at every step. -/
theorem propagate_fibres {C : Set A} (closed : IsClosed C)
    (scale : ∀ (c : ℝ≥0) (x : A), x ∈ C → c • x ∈ C)
    (stable : ∀ {I : Type} [Fintype I] {ν : I ↪ OnePoint F} {z : I → A} {p},
      p ∉ Set.range ν → (∀ i, z i ∈ C) → (hnFiltration ν z).fibre p ∈ C)
    (member : Ω ∈ hnClosure A) (often : ∃ᶠ s in cofinite, Ω.fibre s ∈ C)
    (p : OnePoint F) : Ω.fibre p ∈ C := by
  let B := {s | Ω.fibre s ∈ C ∧ s ≠ p}
  have infinite : B.Infinite :=
    frequently_cofinite_iff_infinite.mp (often.and_eventually (eventually_cofinite_ne p))
  let u := infinite.natEmbedding
  let v := u.trans (Function.Embedding.subtype (· ∈ B))
  have lim := (sparse_reconstruction (X := A) (by
    intro I _ ν z s off t le
    exact adelic_full_contact z off le) v).mp member
  refine closed.mem_of_tendsto (((continuous_fibre p).tendsto _).comp lim) ?_
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,meanHNFiltration,fibre_smul]
  exact scale _ _ (stable (fun ⟨j,hj⟩ => (u j.val).property.2 hj)
    (fun j => scale _ _ (u j.val).property.1))

/-- Centering on any infinite set forces centering everywhere. -/
theorem centered_fibres (member : Ω ∈ hnClosure A)
    (often : ∃ᶠ s in cofinite, IsCentered (Ω.fibre s)) (p : OnePoint F) :
    IsCentered (Ω.fibre p) := by
  refine ⟨propagate_fibres isSubcone_centered.isClosed isSubcone_centered.smul_mem
    ?_ member (often.mono fun _ h => h.mem) p⟩
  intro I _ ν z s off mem
  have : ∀ i, IsCentered (z i) := fun i => ⟨mem i⟩
  exact (isCentered_fibre_hnFiltration off).mem

/-- Equivariance under local permutations preserves dependence at every point. -/
theorem depends_fibre {I : Type} [Fintype I] {ν : I ↪ OnePoint F} {z : I → A}
    (hz : ∀ i, DependsOnVar (z i) Z) (s : OnePoint F) :
    DependsOnVar ((hnFiltration ν z).fibre s) Z := by
  intro g h
  have fix : (fun i => g • z i) = z := funext fun i => hz i g h
  rw [← Symmetry.ofLocalPerm_smul, isSymmetryAction_ofConst.fibre]
  simp only [Symmetry.ofLocalPerm_smul,fix]

/-- The observations need not be at the points used in a presentation. -/
theorem depends_fibres (member : Ω ∈ hnClosure A)
    (often : ∃ᶠ s in cofinite, DependsOnVar (Ω.fibre s) Z) (p : OnePoint F) :
    DependsOnVar (Ω.fibre p) Z := by
  refine propagate_fibres (C := {x | DependsOnVar x Z}) ?_
    (fun c _ h => DependsOnVar.nnreal_smul h c)
    (fun _ h => depends_fibre h _) member often p
  simp only [DependsOnVar,Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const_smul g) continuous_id

end JetGeometry
