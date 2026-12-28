import DirectFlags

/-!
# Graphs with a common complement

Give the graph weight one and the vertical
summand weight zero. Changing the sign leaves
the same flag for every graph.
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

theorem graph_levels (t : ℝ) :
    levels basis(A) weights₀ t = if t ≤ 0 then ⊤ else if t ≤ 1 then A.graph else ⊥ := by
  have h (x : I → ℝ) (y : I → ℝ) :
      levels basis(A) (Sum.elim x y) t =
        (levels b x t).map (LinearMap.id.prod A) ⊔
          (levels b y t).map (LinearMap.inr k V V) := by
    have u : levels basis(A) (Sum.elim x y) t =
        (levels base₀ (Sum.elim x y) t).map (shear(A)).toLinearMap := by
      rw [levels,levels,Basis.coe_map,Submodule.map_span,image_image]
      rfl
    rw [u,prod_levels,Submodule.map_sup,← Submodule.map_comp,← Submodule.map_comp]
    have l : (shear(A)).toLinearMap.comp (LinearMap.inl k V V) = LinearMap.id.prod A := by
      ext <;> simp [LinearEquiv.skewProd_apply]
    have r : (shear(A)).toLinearMap.comp (LinearMap.inr k V V) = LinearMap.inr k V V := by
      ext <;> simp [LinearEquiv.skewProd_apply]
    rw [l,r]
  by_cases h₀ : t ≤ 0
  · have eq : {j | t ≤ weights₀ j} = univ := by
      apply Set.eq_univ_of_forall
      rintro (i|i)
      · exact h₀.trans zero_le_one
      exact h₀
    rw [levels,eq,image_univ,Basis.span_eq,ite_eq_left h₀]
  rw [h,level_zero,ite_eq_right h₀,Submodule.map_bot,sup_bot_eq,ite_eq_right h₀]
  by_cases h₁ : t ≤ 1 <;> simp [levels,h₁,b.span_eq,LinearMap.graph_eq_range_prod]

theorem reverse_graph :
    flag basis(A) (-weights₀) = flag basis(B) (-weights₀) := by
  apply Subtype.ext
  funext t
  change levels basis(A) (-weights₀) t = levels basis(B) (-weights₀) t
  by_cases h : t ≤ -1
  · have eq : {j | t ≤ (-weights₀) j} = univ := by
      apply Set.eq_univ_of_forall
      rintro (i|i) <;> simp <;> linarith
    simp only [levels,eq,image_univ,Basis.span_eq]
  unfold levels
  congr 1
  refine Set.image_congr fun i hi => ?_
  cases i with
  | inl i => simp [h] at hi
  | inr i => simp [Basis.prod_apply,LinearEquiv.skewProd_apply]

end HeightGeometry.Flags
