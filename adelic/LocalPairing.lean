import BundleRay

/-!
# Local measurement of a global pairing

At exact degree, a test of maximum value gives an upper bound on
the pairing with any other filtration. One extra mark at infinity
bounds the sum of the errors over all distinct integral centres.
-/

noncomputable section
open NumberField Filter Topology ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {T : OnePoint (𝓞 F) → A → ℝ → Prop} {Ω Ψ : LimitBundleFiltration A}
  {x : 𝓞 F → A} {u : A} {t : 𝓞 F → ℝ≥0} {d b : ℝ}

/-- A local degree that attains the norm bound at Ω dominates
the pairing with Ω on the whole cone. -/
theorem pairing_le_local {v : OnePoint F} {y : A} {r : ℝ≥0} (Ψ : LimitBundleFiltration A)
    (size : ‖y‖ = ‖Ω‖) (gain : r * ‖Ω‖^2 ≤ localParabolicDegree v (r • y) Ω) :
    r * ⟪Ψ,Ω⟫ ≤ localParabolicDegree v (r • y) Ψ := by
  rw [CatZeroCone.inner_comm]
  refine mul_inner_le_of_lipschitz Ψ r.coe_nonneg (fun c => ?_) gain
  rw [← localParabolicDegree_smul_right]
  grw [localParabolicDegree_sub_le_norm_mul_dist,CatZeroCone.norm_smul,size,mul_comm]

local notation "L" s:max => localParabolicDegree ((s : F) : OnePoint F) (t s • x s) Ψ

/-- The same weight at infinity controls every finite sum.
Its cost depends on Ψ and the pole, but is independent of the
number of points and the individual scalars. -/
theorem sum_local_error (meets : Ω.MeetsConditions T d) (pole : T .infty u b)
    (pays : d + ⟪Ω,const u⟫ ≤ b) (size : ∀ s, ‖x s‖ = ‖Ω‖)
    (tested : ∀ s : 𝓞 F, T s (t s • x s) (t s * ‖Ω‖^2))
    (finite : Ψ.HasFiniteDegree) (S : Finset (𝓞 F)) :
    ∑ s ∈ S, (L s - t s * ⟪Ψ,Ω⟫) ≤
      Ψ.degree + ‖Ψ‖ * ‖u‖ - localParabolicDegree .infty u Ψ := by
  let q (i : Option ↥S) := i.elim (.infty : OnePoint (𝓞 F)) fun j => (j.val : OnePoint (𝓞 F))
  have inj : q.Injective := by
    rintro (_ | i) (_ | j) h <;> simp_all [q]
  let m := ∑ i : ↥S, t i.val
  have ray := global_ray (q := q) (x := fun i => x i.val) (w := fun i => t i.val)
    meets inj pole (fun i => size i.val) (fun i => tested i.val) pays
  let z (i : Option ↥S) := i.elim u fun j => t j.val • x j.val
  have upper := parabolicDegree_le_inner_hnFiltration (markedPointEmbedding inj) z finite
  unfold z at upper
  rw [ray,parabolicDegree,Fintype.sum_option] at upper
  have shift := inner_sub_inner_le Ψ (const u ∔ m • Ω) (m • Ω)
  rw [dist_comm,coneAdd_comm (const u),dist_self_coneAdd,norm_const,
    CatZeroCone.inner_smul_right] at shift
  have bound : localParabolicDegree .infty u Ψ + ∑ s ∈ S, L s - Ψ.degree ≤
      ⟪Ψ,m • Ω ∔ const u⟫ := by
    rw [coneAdd_comm]
    rw [← Finset.sum_coe_sort S (fun s => L s)]
    exact upper
  rw [Finset.sum_sub_distrib,← Finset.sum_mul]
  have mass : (m : ℝ) = ∑ s ∈ S, (t s : ℝ) := by simp [m,Finset.sum_coe_sort]
  rw [← mass]
  linarith

/-- A single pole gives an absolutely summable error over all
integral centres, for every competitor of finite degree. -/
theorem summable_local_error (meets : Ω.MeetsConditions T d) (degree : Ω.degree = d)
    (pole : T .infty u b) (pays : d + ⟪Ω,const u⟫ ≤ b)
    (size : ∀ s, ‖x s‖ = ‖Ω‖) (tested : ∀ s : 𝓞 F, T s (t s • x s) (t s * ‖Ω‖^2))
    (finite : Ψ.HasFiniteDegree) :
    (∀ s : 𝓞 F, t s * ⟪Ψ,Ω⟫ ≤ L s) ∧
    Summable (fun s : 𝓞 F => L s - t s * ⟪Ψ,Ω⟫) ∧
    ∑' s : 𝓞 F, (L s - t s * ⟪Ψ,Ω⟫) ≤
      Ψ.degree + ‖Ψ‖ * ‖u‖ - localParabolicDegree .infty u Ψ := by
  have le (s : 𝓞 F) : t s * ⟪Ψ,Ω⟫ ≤ L s := by
    have gain := meets.sub_le (tested s)
    rw [degree] at gain
    exact pairing_le_local Ψ (size s) ((sub_le_sub_iff_right _).mp gain)
  have pos : 0 ≤ (fun s : 𝓞 F => L s - t s * ⟪Ψ,Ω⟫) := fun s => sub_nonneg.mpr (le s)
  have bound := sum_local_error meets pole pays size tested finite
  exact ⟨le,summable_of_sum_le pos bound,Real.tsum_le_of_sum_le pos bound⟩

end JetGeometry
