import BundleRay

/-!
# How much distance the fibres can lose

Suppose that each filtration has a pole at infinity that pays its
degree. The two poles need not agree. The three distances between
zero and the two poles bound the total loss at the finite marks.
-/

noncomputable section
open NumberField Filter Topology ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω Ψ : LimitBundleFiltration A} {u v : A}

/-- Compare two exact rays on the same marked set. Only the
weights at the extra point enter the upper bound. -/
theorem ray_distance [Fintype I] {ν : Option I ↪ OnePoint F} {x y : I → A}
    {w : I → ℝ≥0}
    (left : hnFiltration ν (·.elim u fun i => w i • x i) = const u ∔ (∑ i, w i) • Ω)
    (right : hnFiltration ν (·.elim v fun i => w i • y i) = const v ∔ (∑ i, w i) • Ψ) :
    ∑ i, (w i : ℝ) * (dist Ω Ψ - dist (x i) (y i)) ≤ ‖u‖ + dist u v + ‖v‖ := by
  let m := ∑ i, w i
  have lip := dist_hnFiltration_le ν (·.elim u fun i => w i • x i)
    (·.elim v fun i => w i • y i)
  rw [left,right,Fintype.sum_option] at lip
  simp only [Option.elim_none,Option.elim_some,dist_smul_smul] at lip
  have triangle := dist_triangle4 (m • Ω) (const u ∔ m • Ω) (const v ∔ m • Ψ) (m • Ψ)
  rw [dist_smul_smul,coneAdd_comm (const u),coneAdd_comm (const v),
    dist_self_coneAdd,dist_comm (m • Ψ ∔ const v),dist_self_coneAdd,norm_const,norm_const]
    at triangle
  rw [coneAdd_comm (const u),coneAdd_comm (const v)] at lip
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← NNReal.coe_sum]
  unfold m at triangle
  linarith

variable {T U : OnePoint (𝓞 F) → A → ℝ → Prop} {d e b c : ℝ} {w : 𝓞 F → ℝ≥0}
local notation "D" s:max => (dist Ω Ψ - dist (Ω.fibre (s : F)) (Ψ.fibre (s : F)))

/-- Different conditions, profiles and allowances are permitted.
The same scalar must be admissible on both sides at each point. -/
theorem fibre_distance_sum (left : Ω.MeetsConditions T d) (right : Ψ.MeetsConditions U e)
    (pole : T .infty u b) (pole' : U .infty v c)
    (pays : d + ⟪Ω,const u⟫ ≤ b) (pays' : e + ⟪Ψ,const v⟫ ≤ c)
    (hit : ∀ s : 𝓞 F, T s (w s • Ω.fibre (s : F)) (w s * ‖Ω‖^2))
    (hit' : ∀ s : 𝓞 F, U s (w s • Ψ.fibre (s : F)) (w s * ‖Ψ‖^2)) :
    Summable (fun s : 𝓞 F => (w s : ℝ) * D s) ∧
    ∑' s : 𝓞 F, (w s : ℝ) * D s ≤ ‖u‖ + dist u v + ‖v‖ := by
  have pos : 0 ≤ (fun s : 𝓞 F => (w s : ℝ) * D s) :=
    fun s => mul_nonneg (w s).coe_nonneg (sub_nonneg.mpr (dist_fibre_le ..))
  have bound (S : Finset (𝓞 F)) : ∑ s ∈ S, (w s : ℝ) * D s ≤ ‖u‖ + dist u v + ‖v‖ := by
    let q (i : Option ↥S) := i.elim (.infty : OnePoint (𝓞 F)) fun j => (j.val : OnePoint (𝓞 F))
    have inj : q.Injective := by
      rintro (_ | i) (_ | j) h <;> simp_all [q]
    have ray := global_ray (q := q) (x := fun i => Ω.fibre (i.val : F)) (w := fun i => w i.val)
      left inj pole (fun _ => norm_fibre ..) (fun i => hit i.val) pays
    have ray' := global_ray (q := q) (x := fun i => Ψ.fibre (i.val : F)) (w := fun i => w i.val)
      right inj pole' (fun _ => norm_fibre ..) (fun i => hit' i.val) pays'
    rw [← Finset.sum_coe_sort S (fun s => (w s : ℝ) * D s)]
    exact ray_distance ray ray'
  exact ⟨summable_of_sum_le pos bound,Real.tsum_le_of_sum_le pos bound⟩

end JetGeometry
