import GraphDistance
import LineReversal

/-!
# One coefficient vector and many frames

A frame specifies a graph and its vertical complement.
All backwards labels agree. Any pair of forward labels
has a common frame. The variance of their difference
is twice the rank distance times the logarithm of
the field size.
-/

noncomputable section
open Module Set
namespace HeightGeometry.Flags
variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]
  (b : Basis I k V) (A B : V →ₗ[k] V)
local notation "Id" => (LinearEquiv.refl k V)
local notation "base₀" => (Basis.prod b b)
local notation "shear(" A ")" => (LinearEquiv.skewProd Id Id A)
local notation "basis(" A ")" => (Basis.map base₀ shear(A))
local notation "weights₀" => (Sum.elim (1 : I → ℝ) (0 : I → ℝ))
open Discrete Discrete.PartitionProfile Gaussian Branch

variable [Fintype k] [Fintype I]

theorem binary_weights {S : Finset Site} (x : S → ℝ) (h : ∀ i, x i = 0 ∨ x i = 1)
    (j : Site) : weights x j = 0 ∨ weights x j = 1 := by
  by_cases e : j ∈ S
  · exact (weights_in x ⟨j,e⟩).symm ▸ h ⟨j,e⟩
  exact Or.inl (weights_out x j e)

include b in
theorem graph_frames :
    ∃ (ξ : Site →₀ ℝ) (g : (V →ₗ[k] V) → LocalPerm),
      (∀ j, ξ j = 0 ∨ ξ j = 1) ∧
      siteVariance ξ = Fintype.card I * Real.log (Fintype.card k) ∧
      ∀ A B : V →ₗ[k] V,
      frame (g A) (-ξ,0) = frame (g B) (-ξ,0) ∧
      ∃ (f : LocalPerm) (x y : Site →₀ ℝ),
        frame (g A) (ξ,0) = frame f (x,0) ∧
        frame (g B) (ξ,0) = frame f (y,0) ∧
        (∀ j, (x-y) j = 0 ∨ (x-y) j = 1 ∨ (x-y) j = -1) ∧
        siteVariance (x-y) =
          2 * (finrank k (LinearMap.range (A-B)) : ℝ) * Real.log (Fintype.card k) := by
  obtain ⟨S,u,⟨e⟩⟩ := choose_block k (I ⊕ I)
  let α : Pattern S ≃ ((V × V) →ₗ[k] k) :=
    (Equiv.piCongrRight e).trans (((base₀).reindex u).constr k).toEquiv
  let chart (c : Basis (I ⊕ I) k (V × V)) := changeBasis e α (c.reindex u)
  let w := fun z : I ⊕ I → ℝ => weights (z ∘ u.symm)
  have key (c : Basis (I ⊕ I) k (V × V)) (z : I ⊕ I → ℝ) :
      frame (chart c) (w z,0) = (profile e α (reindex u (flag c z)),0) := by
    rw [reindex_flag,profile_flag]
    rfl
  refine ⟨w weights₀,fun A => chart basis(A),?_,?_,fun A B => ⟨?_,?_⟩⟩
  · apply binary_weights
    intro j
    simp only [Function.comp_apply]
    cases u.symm j <;> simp
  · rw [show w weights₀ = weights (weights₀ ∘ u.symm) from rfl,weights_var (symbol_card e)]
    simp only [Function.comp_apply]
    rw [u.symm.sum_comp (fun i => (weights₀ i)^2)]
    simp [Fintype.sum_sum_type]
  · have neg : -w weights₀ = w (-weights₀) := (weights_minus _).symm
    rw [neg,key,key,reverse_graph b A B]
  obtain ⟨c,x,y,l,r,d⟩ := graph_distance b A B
  refine ⟨chart c,w x,w y,by rw [key,key,l],by rw [key,key,r],?_,?_⟩
  · intro j
    have dx := binary_weights (x ∘ u.symm) (fun i => (graph_coords b A l).2 (u.symm i)) j
    have dy := binary_weights (y ∘ u.symm) (fun i => (graph_coords b B r).2 (u.symm i)) j
    unfold w
    rw [Finsupp.sub_apply]
    rcases dx with dx|dx <;> rcases dy with dy|dy <;> norm_num [dx,dy]
  unfold w
  rw [← weights_sub,weights_var (symbol_card e)]
  change (∑ j : S, (x (u.symm j) - y (u.symm j)) ^ 2) * _ = _
  rw [u.symm.sum_comp (fun i => (x i-y i)^2),d]

end HeightGeometry.Flags
