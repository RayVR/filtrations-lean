import ResponsePairing

/-!
# The best coefficient in the local degree bounds

Take the nearest point P of the closed cone to a filtration of
finite degree. The least coefficient c in a uniform upper bound
for sums of local degrees by c times the sum of the norms, plus
a constant, is the norm of P. Every infinite set of points gives
the same coefficient.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A} {S : Set (OnePoint F)} {c : ℝ}

local notation "projection" => IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P

/-- The gradient of the pairing is the unique nearest point.
The squared length lost to projection is the squared distance. -/
theorem projection_exists (Ω : LimitBundleFiltration A) :
    ∃! P, IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P ∧
      ‖P‖^2 + dist Ω P ^ 2 = ‖Ω‖^2 ∧
      ∀ H ∈ hnClosure A, dist Ω P ^ 2 + dist P H ^ 2 ≤ dist Ω H ^ 2 := by
  let g := fun H => ⟪Ω,H⟫
  let P := gradientOn (hnClosure A) g
  have nearest : IsGradientOn (hnClosure A) g P :=
    (adelic_subcone A).isGradientOn_gradientOn (by unfold g; fun_prop)
      (C := ‖Ω‖) (fun _ => inner_le_norm_mul_norm ..)
      (fun _ _ => CatZeroCone.inner_smul_right ..) (fun _ _ => inner_add_inner_le ..)
  have eq : ⟪Ω,P⟫ = ‖P‖^2 := nearest.apply_self_eq_norm_sq
  refine ⟨P,⟨nearest,?_,?_⟩,fun _ h => nearest.unique h.1⟩
  · rw [dist_sq_eq,eq]
    ring
  intro H mem
  have bound : ⟪Ω,H⟫ ≤ ⟪P,H⟫ := nearest.le_inner H mem
  rw [dist_sq_eq,dist_sq_eq,dist_sq_eq,eq]
  linarith

/-- If all finite sums have a common bound, repeat a small
contact test on distinct points to remove the additive allowance. -/
theorem pairing_of_sum_bound (many : S.Infinite) {D : ℝ}
    (bound : ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F), (∀ i, ν i ∈ S) →
      ∀ y : I → A, ∑ i, localParabolicDegree (ν i) (y i) Ω ≤ D + c * ∑ i, ‖y i‖)
    {H : LimitBundleFiltration A} (member : H ∈ hnClosure A) : ⟪Ω,H⟫ ≤ c * ‖H‖ := by
  refine closure_minimal ?_ (isClosed_le (f := fun h => ⟪Ω,h⟫) (g := fun h => c*‖h‖)
    (by fun_prop) (by fun_prop)) member
  rintro _ ⟨I,fin,ν,z,r,rfl⟩
  let h := hnFiltration ν z
  change ⟪Ω,r • h⟫ ≤ c * ‖r • h‖
  rw [CatZeroCone.inner_smul_right,CatZeroCone.norm_smul,mul_left_comm c]
  refine mul_le_mul_of_nonneg_left ?_ r.coe_nonneg
  let t := (Nat.card I + 1 : ℝ≥0)⁻¹
  have pos : 0 < (t : ℝ) := by unfold t; positivity
  have scale : t * Nat.card I ≤ 1+t :=
    le_add_right (inv_mul_le_one_of_le₀ le_self_add zero_le)
  let u := (many.sdiff (Set.finite_range ν)).natEmbedding
  by_contra! larger
  have gain : 0 < t * (⟪Ω,h⟫ - c*‖h‖) := mul_pos pos (sub_pos.mpr larger)
  obtain ⟨n,hn⟩ := exists_nat_gt (D / (t * (⟪Ω,h⟫ - c*‖h‖)))
  let μ : Fin n ↪ OnePoint F :=
    (Fin.valEmbedding.trans u).trans (Function.Embedding.subtype (· ∈ S \ Set.range ν))
  let y := fun i => t • h.fibre (μ i)
  have hit (i : Fin n) : t * ⟪Ω,h⟫ ≤ localParabolicDegree (μ i) (y i) Ω :=
    pairing_le_local Ω (norm_fibre ..) (adelic_full_contact z (u i.val).property.2 scale)
  have le := (Finset.sum_le_sum (s := Finset.univ) fun i _ => hit i).trans
    (bound μ (fun i => (u i.val).property.1) y)
  have sizes (i : Fin n) : ‖y i‖ = t * ‖h‖ := by rw [show y i = t • h.fibre (μ i) from rfl,
    CatZeroCone.norm_smul,norm_fibre]
  simp only [sizes,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  linarith only [le,(div_lt_iff₀ gain).mp hn]

/-- The same degree allowance works for every finite set of
observations. Only the linear coefficient has to be optimal. -/
theorem projection_bound (finite : Ω.HasFiniteDegree) (nearest : projection)
    {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → A) :
    ∑ i, localParabolicDegree (ν i) (z i) Ω ≤ Ω.degree + ‖P‖ * ∑ i, ‖z i‖ := by
  have mem : hnFiltration ν z ∈ hnClosure A :=
    subset_closure ⟨I,inferInstance,ν,z,1,(one_smul ..).symm⟩
  have bound := (parabolicDegree_le_inner_hnFiltration ν z finite).trans
    ((nearest.le_inner _ mem).trans ((inner_le_norm_mul_norm ..).trans
      (mul_le_mul_of_nonneg_left (norm_hnFiltration_le ν z) (CatZeroCone.norm_nonneg _))))
  rw [parabolicDegree] at bound
  linarith only [bound]

/-- The best nonnegative slope is the length of the nearest
point. The competing additive constant is unrestricted. -/
theorem least_slope (finite : Ω.HasFiniteDegree) (nearest : projection)
    (many : S.Infinite) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∃ D : ℝ, ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F),
      (∀ i, ν i ∈ S) → ∀ z : I → A,
        ∑ i, localParabolicDegree (ν i) (z i) Ω ≤ D + c * ∑ i, ‖z i‖} ‖P‖ := by
  refine ⟨⟨CatZeroCone.norm_nonneg _,Ω.degree,fun ν _ => projection_bound finite nearest ν⟩,?_⟩
  rintro b ⟨pos,D,bound⟩
  have le := nearest.norm_sq_le.trans (pairing_of_sum_bound many bound nearest.mem)
  rcases (CatZeroCone.norm_nonneg P).eq_or_lt with eq | gt
  · exact eq.symm.trans_le pos
  rw [sq] at le
  exact le_of_mul_le_mul_right le gt

end JetGeometry
