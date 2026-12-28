import DeletionDegree

/-!
# Costs based on a bounded number of coordinates

A cost may use all small projections and all subspaces of
vectors with small support. Assume it increases under inclusion
of these data. Subtract the cost of the source and add that of
the kernel. This leaves the supremum unchanged.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter
  Topology Discrete GaussianModel AdelicModel
open Tensor (mass mass_nonneg)
open scoped House

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : AdelicModel F} {S : A.M.Sub ι} {l : ι → ℝ}

/-- The formula allows the cost to depend jointly on the
whole list of projections and supports. No additivity is required. -/
theorem projection_cost (A : AdelicModel F) {S : A.M.Sub ι} (hs : IsDefinableFrom A.steps S)
    (l : ι → ℝ) (k m : ℕ) (c : ∀ {J : Type} [Fintype J], A.M.Sub J → ℝ)
    (compare : ∀ {J : Type} [Fintype J] (U V : A.M.Sub J),
      (∀ T : Finset J, T.card ≤ k → ∀ x ∈ U, ∃ y ∈ V, ∀ i ∈ T, y i = x i) →
      (∀ T : Finset J, T.card ≤ m → ∀ x ∈ U, (∀ i ∉ T, x i = 0) → x ∈ V) → c U ≤ c V) :
    (⨆ P : {P : A.Presentation S // P.FitsIn l},
      P.val.deg + c P.val.kernel.sub - c P.val.A.sub) = A.boxDeg l S := by
  let D := {P : A.Presentation S // P.FitsIn l}
  let score := fun P : D => P.val.deg + c P.val.kernel.sub - c P.val.A.sub
  have upper (P : D) : score P ≤ A.boxDeg l S := by
    have le : c P.val.kernel.sub ≤ c P.val.A.sub :=
      compare _ _ (fun _ _ x hx => ⟨x,(Sub.mem_infKer.mp hx).1,fun _ _ => rfl⟩)
        (fun _ _ _ hx _ => (Sub.mem_infKer.mp hx).1)
    unfold score
    linarith only [le,P.property.le_boxDeg]
  have := nonempty_fitsIn (𝒜 := A) hs l
  refine le_antisymm (ciSup_le upper) (le_of_forall_pos_le_add fun ε pos => ?_)
  obtain ⟨P,fit,del,supp,near⟩ := two_sided_approximation A hs l k m pos
  have le := compare P.A.sub P.kernel.sub (kernel_coordinates del)
    (fun T h x hx zero => Sub.mem_infKer.mpr ⟨hx,supp T h x hx zero⟩)
  have bound := le_ciSup (f := score) ⟨_,Set.forall_mem_range.mpr upper⟩ ⟨P,fit⟩
  change A.boxDeg l S ≤ (⨆ p, score p) + ε
  change P.deg + c P.kernel.sub - c P.A.sub ≤ ⨆ p, score p at bound
  linarith only [le,bound,near]

/-- Even one output coordinate can reveal the difference.
If the whole source and the kernel have the same images
under all scalar rows, the target is zero. -/
theorem all_rows_zero (P : A.Presentation S)
    (equal : ∀ t : Matrix Unit P.A.ι F, P.A.sub.map t ≤ P.kernel.sub.map t) :
    S = ⊥ := by
  refine le_bot_iff.mp ?_
  intro y hy
  obtain ⟨x,hx,hxy⟩ := Sub.mem_map.mp (P.map_eq.symm ▸ hy :
    y ∈ P.A.sub.map (P.p.mapAlgebraMap F))
  have hz : y = 0 := by
    funext i
    let row := selectionMatrix F (fun _ : Unit => i)
    let t := row * (P.p.mapAlgebraMap F)
    have h := equal t (Sub.mem_map.mpr ⟨x,hx,rfl⟩)
    obtain ⟨z,hz,eq⟩ := Sub.mem_map.mp h
    have zero := (Sub.mem_infKer.mp hz).2
    change (P.p.mapAlgebraMap F).onTuples z = 0 at zero
    unfold t at eq
    rw [onTuples_mul,onTuples_mul,zero,hxy,map_zero,onTuples_selectionMatrix] at eq
    exact congrFun eq.symm ()
  rw [hz]
  exact zero_mem _

end JetGeometry
