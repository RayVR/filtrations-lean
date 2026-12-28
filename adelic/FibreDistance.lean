import BundleRay

/-!
# Loss of distance at the fibres

Evaluate two limit filtrations at a family of integral points.
Evaluation can decrease their distance. If both filtrations obey
the global formula on all finite subsets, the total decrease is
bounded by the norms of the two poles and their distance.
-/

noncomputable section
open NumberField Filter Topology ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Finset
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F J I : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω Ψ : LimitBundleFiltration A} {u v : A} {t : ℝ≥0}

/-- Compare two global formulas on the same nodes with the same
multipliers. -/
theorem distance_budget [Fintype I] (ν : Option I ↪ OnePoint F) (w : I → ℝ≥0)
    (x y : I → A)
    (left : hnFiltration ν (·.elim u fun i => w i • x i) = const u ∔ (∑ i, w i) • Ω)
    (right : hnFiltration ν (·.elim v fun i => w i • y i) = const v ∔ (∑ i, w i) • Ψ) :
    ∑ i, (w i : ℝ) * (dist Ω Ψ - dist (x i) (y i)) ≤ ‖u‖ + dist u v + ‖v‖ := by
  let m := ∑ i, w i
  have middle := dist_hnFiltration_le ν (·.elim u fun i => w i • x i)
    (·.elim v fun i => w i • y i)
  rw [left,right] at middle
  have bound : dist (m • Ω) (m • Ψ) ≤
      ‖u‖ + (dist u v + ∑ i, (w i : ℝ) * dist (x i) (y i)) + ‖v‖ := by
    calc
      _ ≤ dist (m • Ω) (const u ∔ m • Ω) + dist (const u ∔ m • Ω) (const v ∔ m • Ψ) +
          dist (const v ∔ m • Ψ) (m • Ψ) :=
        (dist_triangle _ (const v ∔ m • Ψ) _).trans
          (add_le_add_left (dist_triangle _ (const u ∔ m • Ω) _) _)
      _ ≤ _ := by
        rw [dist_comm (m • Ω),dist_coneAdd_self,dist_coneAdd_self,norm_const,norm_const]
        exact add_le_add_left (add_le_add_right
          (by simpa [dist_smul_smul,m] using middle) _) _
  rw [dist_smul_smul] at bound
  simp only [m,NNReal.coe_sum,Finset.sum_mul] at bound
  simp only [mul_sub,sum_sub_distrib]
  linarith

/-- Add the point at infinity to a finite subset of the centres. -/
def withPole (p : J ↪ 𝓞 F) (S : Finset J) : Option S ↪ OnePoint (𝓞 F) :=
  (Function.Embedding.trans (Function.Embedding.subtype (· ∈ S)) p).optionMap

/-- The global formula with one common scalar t on each finite set. -/
def hasRay (p : J ↪ 𝓞 F) (t : ℝ≥0) (Ω : LimitBundleFiltration A) (u : A) : Prop :=
  ∀ S : Finset J, hnFiltration (markedPointEmbedding (withPole p S).injective)
    (·.elim u fun i => t • Ω.fibre (p i : F)) = const u ∔ (∑ _ : S, t) • Ω

variable {p : J ↪ 𝓞 F}

/-- The finite tests imply the global formula for all subsets. -/
theorem hasRay_of_tests {T : OnePoint (𝓞 F) → A → ℝ → Prop} {d b : ℝ}
    (meets : Ω.MeetsConditions T d) (pole : T .infty u b)
    (pays : d + ⟪Ω,const u⟫ ≤ b)
    (samples : ∀ j, T (p j) (t • Ω.fibre (p j : F)) (t * ‖Ω‖^2)) :
    hasRay p t Ω u := by
  intro S
  let x (i : S) := Ω.fibre (p i : F)
  have sizes (i : S) : ‖x i‖ = ‖Ω‖ := Ω.norm_fibre _
  exact global_ray (w := fun _ => t) meets (withPole p S).injective pole sizes
    (fun i => samples i) pays

/-- The sum of all losses is finite. In particular, the distances
of the fibres converge to the global distance off finite sets. -/
theorem summable_loss (positive : 0 < t)
    (left : hasRay p t Ω u) (right : hasRay p t Ψ v) :
    let loss (j : J) := dist Ω Ψ - dist (Ω.fibre (p j : F)) (Ψ.fibre (p j : F))
    Summable loss ∧ (∑' j, loss j) ≤ (‖u‖ + dist u v + ‖v‖) / t ∧
    Tendsto (fun j => dist (Ω.fibre (p j : F)) (Ψ.fibre (p j : F))) cofinite
      (𝓝 (dist Ω Ψ)) := by
  intro loss
  have pos : 0 ≤ loss := fun j => sub_nonneg.mpr (dist_fibre_le ..)
  have bound (S : Finset J) : ∑ j ∈ S, loss j ≤ (‖u‖ + dist u v + ‖v‖) / t := by
    have budget := distance_budget (markedPointEmbedding (withPole p S).injective)
      (fun _ => t) (fun i => Ω.fibre (p i : F)) (fun i => Ψ.fibre (p i : F)) (left S) (right S)
    rw [le_div_iff₀ (by exact_mod_cast positive : (0 : ℝ) < t),mul_comm,Finset.mul_sum]
    exact (Finset.sum_attach S (fun i => (t : ℝ)*loss i)).symm.le.trans budget
  have conv := summable_of_sum_le pos bound
  refine ⟨conv,conv.tsum_le_of_sum_le bound,?_⟩
  have lim := conv.tendsto_cofinite_zero.const_sub (dist Ω Ψ)
  simpa [loss] using lim

end JetGeometry
