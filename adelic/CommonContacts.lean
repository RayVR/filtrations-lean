import JointTests

/-!
# Uniqueness from sharp local contacts

Two limit filtrations within a common norm bound agree if
they have the same sharp tests at infinitely many distinct
points. Their degrees need only be finite.
-/

noncomputable section
open NumberField Filter Topology ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω Ψ : LimitBundleFiltration A} {ρ : ℝ} {t : ℝ≥0}
  {s : ℕ ↪ OnePoint (𝓞 F)} {x : ℕ → A}

local notation "atF" p:max => OnePoint.map (algebraMap (𝓞 F) F) p

/-- The sharp tests determine the limit filtration without a common degree allowance. -/
theorem common_contacts (pos : 0 < t) (size : ∀ j, ‖x j‖ = ρ)
    (finite : Ω.HasFiniteDegree) (finite' : Ψ.HasFiniteDegree)
    (left : ‖Ω‖ ≤ ρ) (right : ‖Ψ‖ ≤ ρ)
    (hit : ∀ j, t * ρ^2 ≤ localParabolicDegree (atF (s j)) (t • x j) Ω)
    (hit' : ∀ j, t * ρ^2 ≤ localParabolicDegree (atF (s j)) (t • x j) Ψ) :
    Ω = Ψ := by
  let T (p : OnePoint (𝓞 F)) (y : A) (b : ℝ) :=
    b ≤ localParabolicDegree (atF p) y Ω ∧ b ≤ localParabolicDegree (atF p) y Ψ
  have tests (j) : T (s j) (t • x j) (t * ρ^2) := ⟨hit j,hit' j⟩
  have h : Ω.MeetsConditions T Ω.degree := by
    refine ⟨finite,?_⟩
    intro I _ q z b ok inj
    exact sub_le_sub (Finset.sum_le_sum fun i _ => (ok i).1) le_rfl
  have k : Ψ.MeetsConditions T Ψ.degree := by
    refine ⟨finite',?_⟩
    intro I _ q z b ok inj
    exact sub_le_sub (Finset.sum_le_sum fun i _ => (ok i).2) le_rfl
  exact tendsto_nhds_unique (recover pos size tests h left) (recover pos size tests k right)

end JetGeometry
