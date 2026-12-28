import GraphFlags
import BasisWeights

/-!
# The distance between two graph flags

In common coordinates the weights are binary.
The common ones count the kernel of the difference.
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

theorem graph_coords {a : Basis (I ⊕ I) k (V × V)} {x : I ⊕ I → ℝ}
    (h : flag basis(A) weights₀ = flag a x) :
    levels a x 1 = A.graph ∧ ∀ i, x i = 0 ∨ x i = 1 := by
  have eq (t) : levels a x t = if t ≤ 0 then ⊤ else if t ≤ 1 then A.graph else ⊥ :=
    (congrFun (congrArg Subtype.val h.symm) t).trans (graph_levels b A t)
  refine ⟨by simp [eq],fun i => ?_⟩
  have inside := (levels_coord a x i (x i)).mpr le_rfl
  have lo : 0 ≤ x i := (levels_coord a x i 0).mp (by simp [eq])
  rcases lo.eq_or_lt with e|pos
  · exact Or.inl e.symm
  right
  rw [eq,ite_eq_right pos.not_ge] at inside
  split at inside
  · rename_i le
    apply le_antisymm le
    apply (levels_coord a x i 1).mp
    rw [eq,ite_eq_right (by norm_num : ¬ (1:ℝ) ≤ 0),ite_eq_left le_rfl]
    exact inside
  exact (a.ne_zero i inside).elim

theorem dim_graph [Module.Finite k V] : finrank k A.graph = finrank k V := by
  rw [LinearMap.graph_eq_range_prod]
  exact LinearMap.finrank_range_of_inj fun _ _ h => congrArg Prod.fst h

theorem graph_intersection [Module.Finite k V] :
    finrank k (A.graph ⊓ B.graph : Submodule k (V × V)) =
      finrank k (LinearMap.ker (A-B)) := by
  let R := LinearMap.ker (A-B)
  let f : R →ₗ[k] (V × V) := (LinearMap.id.prod A).comp R.subtype
  have eq : A.graph ⊓ B.graph = LinearMap.range f := by
    ext y
    rw [Submodule.mem_inf,LinearMap.mem_graph_iff,LinearMap.mem_graph_iff]
    constructor
    · rintro ⟨a,c⟩
      exact ⟨⟨y.1,LinearMap.mem_ker.mpr (sub_eq_zero.mpr (a.symm.trans c))⟩,
        Prod.ext rfl a.symm⟩
    rintro ⟨x,rfl⟩
    exact ⟨rfl,sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)⟩
  rw [eq]
  exact LinearMap.finrank_range_of_inj fun _ _ h => Subtype.ext (congrArg Prod.fst h)

variable [Fintype I]

open Classical in
theorem count_basis (s : Set I) : (finrank k (Submodule.span k (b '' s)) : ℝ) =
    ∑ i, if i ∈ s then (1:ℝ) else 0 := by
  let a := Finset.univ.filter (fun i => i ∈ s)
  have h : (a : Set I) = s := by ext; simp [a]
  have r := Bases.card (b.linearIndependent.linearIndepOn (s := (a : Set I)))
  rw [Bases.size,h] at r
  rw [r]
  simp [a]

theorem binary_distance (x y : I → ℝ)
    (a : ∀ i, x i = 0 ∨ x i = 1) (c : ∀ i, y i = 0 ∨ y i = 1) :
    ∑ i, (x i - y i) ^ 2 =
      2 * (finrank k (levels b x 1 ⊔ levels b y 1 : Submodule k V) : ℝ)
        - finrank k (levels b x 1) - finrank k (levels b y 1) := by
  classical
  rw [levels,levels,← Submodule.span_union,← Set.image_union,count_basis,
    count_basis,count_basis,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases a i with h|h <;> rcases c i with e|e <;> norm_num [h,e]

theorem graph_distance :
    ∃ (a : Basis (I ⊕ I) k (V × V)) (x y : I ⊕ I → ℝ),
      flag basis(A) weights₀ = flag a x ∧ flag basis(B) weights₀ = flag a y ∧
      ∑ i, (x i-y i)^2 = 2 * (finrank k (LinearMap.range (A-B)) : ℝ) := by
  let := Module.Finite.of_basis b
  obtain ⟨a,x,y,h,m⟩ := common (flag basis(A) weights₀) (flag basis(B) weights₀)
  obtain ⟨l,u⟩ := graph_coords b A h
  obtain ⟨r,v⟩ := graph_coords b B m
  refine ⟨a,x,y,h,m,?_⟩
  rw [binary_distance a x y u v,l,r,dim_graph,dim_graph]
  have e := Submodule.finrank_sup_add_finrank_inf_eq A.graph B.graph
  rw [graph_intersection,dim_graph,dim_graph] at e
  have d := (A-B).finrank_range_add_finrank_ker
  have ex := congrArg (fun n : ℕ => (n:ℝ)) e
  have dx := congrArg (fun n : ℕ => (n:ℝ)) d
  push_cast at ex dx
  linarith only [ex,dx]

end HeightGeometry.Flags
