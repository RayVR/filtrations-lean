import HNConvex
import SparseReconstruction

/-!
# The cone determined by the fibres

Assume uniform full contact away from the marks. The metric
closure of the rays is a closed convex cone. Evaluating along
any family of points that escapes finite sets gives a cone
embedding into the corresponding ultralimit.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone CatZeroCone.Ultralimit RankModule
open Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {X : Type*} [CatZeroCone X] [WeightCone K M X] {Ω Ψ : LimitBundleFiltration X}
    (contact : ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint K) (z : I → X),
      ∀ {s}, s ∉ Set.range ν → ∀ {r : ℝ≥0}, r * Nat.card I ≤ 1+r →
        r * ‖hnFiltration ν z‖^2 ≤
          localParabolicDegree s (r • (hnFiltration ν z).fibre s) (hnFiltration ν z))

include contact

/-- The closure of the individual rays is already a subcone. -/
theorem hn_isSubcone : IsSubcone (hnClosure X) where
  isClosed := isClosed_closure
  zero_mem := by
    let ν : Unit ↪ OnePoint K :=
      ⟨fun _ => .infty,Function.injective_of_subsingleton _⟩
    exact subset_closure ⟨Unit,inferInstance,ν,fun _ => (0 : X),0,(zero_smul ..).symm⟩
  smul_mem c _ mem := hnClosure_smul mem c
  coneAdd_mem _ left _ right := hnClosure_add contact left right

/-- The ordinary cofinite limit recovers the inner product.
This limit has no dependence on an ultrafilter. -/
theorem closure_inner (left : Ω ∈ hnClosure X) (right : Ψ ∈ hnClosure X) :
    Tendsto (fun s => ⟪Ω.fibre s,Ψ.fibre s⟫) cofinite (𝓝 ⟪Ω,Ψ⟫) := by
  have norm {a : LimitBundleFiltration X} (mem : a ∈ hnClosure X) :
      Tendsto (fun s => ‖a.fibre s‖) cofinite (𝓝 ‖a‖) := by
    have zero (s : OnePoint K) : (0 : LimitBundleFiltration X).fibre s = 0 := by
      apply dist_eq_zero.mp
      exact le_antisymm (by
        rw [← CatZeroCone.norm_def]
        simpa using norm_fibre_le (0 : LimitBundleFiltration X) s) dist_nonneg
    simpa only [zero,← CatZeroCone.norm_def] using
      closure_distance contact mem (hn_isSubcone contact).zero_mem
  simp only [CatZeroCone.inner_def]
  exact ((((norm left).pow 2).add ((norm right).pow 2)).sub
    ((closure_distance contact left right).pow 2)).div_const _

/-- Any ultrafilter that sees the points escape finite sets gives
an isometric realization. It preserves inner products and cone sums. -/
theorem fibre_embedding {D : Type*} {𝒰 : Ultrafilter D} {s : D → OnePoint K}
    (escapes : Tendsto s 𝒰 cofinite) :
    letI := (hn_isSubcone contact).catZeroCone
    IsConeEmbedding (fun a : hnClosure X =>
      ofFamily 𝒰 (X := fun _ => X) fun i => a.val.fibre (s i)) := by
  let inst := (hn_isSubcone contact).catZeroCone
  let e (a : hnClosure X) := ofFamily 𝒰 (X := fun _ => X) fun i => a.val.fibre (s i)
  have rep (a : hnClosure X) : Represents (fun i => a.val.fibre (s i)) (e a) :=
    ⟨isBoundedUnder_of_eventually_le (a := ‖a.val‖)
      (Eventually.of_forall fun i => norm_fibre_le ..),rfl⟩
  exact ⟨fun a b => tendsto_nhds_unique ((rep a).tendsto_inner (rep b))
    ((closure_inner contact a.property b.property).comp escapes)⟩

end JetGeometry
