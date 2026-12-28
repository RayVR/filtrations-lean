import ConeProduct
import LocalProduct
import AtScale
import SamplingDensity
import TestBoundary

/-!
# What tests of finite height can see

Allow the height scale to depend on the test weight. The allowed
weights are precisely the limits of bounded jump filtrations.
On the closed cone the corresponding local degrees determine
exactly one coordinate, even if both inputs have finite degree.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone
  CatZeroCone.Ultralimit Filter Topology HeightGeometry HeightGeometry.Rate
  FiltrationCone Discrete ModP
open scoped NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω Ψ : LimitBundleFiltration A} {D E : ℝ}

theorem height_scale_iff (z : A) :
    (∃ q : ℕ → ℝ≥0, (∀ n, 0 < q n) ∧ Tendsto q (hyperfilter ℕ) atTop ∧
      ∃ c, At q z c) ↔ boundedPart z = z := by
  rw [boundedPart_eq_iff,← domains]
  constructor
  · rintro ⟨q,pos,lim,h⟩
    exact ⟨q,pos,lim,subset_closure h⟩
  intro h
  obtain ⟨q,pos,lim,_,zero⟩ := common_zero (fun _ : Unit => z) continuous_const
    (fun _ => (domains z).mp h) 0
  exact ⟨q,pos,lim,0,zero q (.of_forall fun _ => le_rfl) ()⟩

theorem height_fixed {z : A} (h : HeightLE z D) : boundedPart z = z :=
  (height_scale_iff _).mp ⟨fun n => n.factorial,NNReal.factorial_pos,
    NNReal.tendsto_coe_atTop.mp (by simpa using tendsto_factorial_hyperfilter),D,
    (Rate.factorial _ _).mpr h⟩

theorem information_fixed {α : Type} (A : FiltrationCone F) (Z : SampleSpace → α) :
    boundedPart (info A Z) = info A Z := height_fixed (heightLE_info_zero Z)

/-- Tests of finite height at some scale determine the regular
coordinate exactly. The scale may vary with the weight. -/
theorem height_tests_iff (left : Ω.HasFiniteDegree) (right : Ψ.HasFiniteDegree)
    (a : Ω ∈ hnClosure A) (b : Ψ ∈ hnClosure A) {S : Set (OnePoint F)} (many : S.Infinite) :
    (∀ s ∈ S, ∀ z : A, (∃ q : ℕ → ℝ≥0, (∀ n, 0 < q n) ∧
      Tendsto q (hyperfilter ℕ) atTop ∧ ∃ c, At q z c) →
        localParabolicDegree s z Ω = localParabolicDegree s z Ψ) ↔
      boundedPart Ω = boundedPart Ψ := by
  constructor
  · intro agree
    refine determined_by_tests (degree_product left).1 (degree_product right).1
      (many.frequently_cofinite.mono fun s hs z => ?_) (boundedPart_member a)
      (boundedPart_member b)
    have f := boundedPart_fixed z
    rw [local_weight_projection (boundedPart_fixed Ω),local_weight_projection (boundedPart_fixed Ψ),
      ← local_degree_projection Ω s f,← local_degree_projection Ψ s f]
    exact agree s hs _ ((height_scale_iff _).mpr f)
  intro eq s _ z h
  have f := (height_scale_iff z).mp h
  rw [local_degree_projection Ω s f,local_degree_projection Ψ s f,eq]

/-- In either of the two sample regimes one moving observation
realizes the whole distance between the regular coordinates. -/
theorem height_distance {T : ℕ → Finset (OnePoint F)}
    (left : Ω.DegreeLE D) (right : Ψ.DegreeLE E)
    (size : Tendsto (fun n => ((T n).card : ℝ) / n.factorial) (hyperfilter ℕ) atTop ∨
      (D + E = 0 ∧ ¬ Tendsto (fun n => ((T n).card : ℝ) / n.factorial)
        (hyperfilter ℕ) (𝓝 0))) :
    ∃ s : ℕ → OnePoint F, (∀ᶠ n in hyperfilter ℕ, s n ∈ T n) ∧
      dist (boundedPart (movingFibre s Ω)) (boundedPart (movingFibre s Ψ)) =
        dist (boundedPart Ω) (boundedPart Ψ) := by
  obtain ⟨s,mem,eq⟩ := density_distance (T := T) (boundedPart_degree left)
    (boundedPart_degree right) ((boundedPart_eq_iff _).mp (boundedPart_fixed Ω))
    ((boundedPart_eq_iff _).mp (boundedPart_fixed Ψ)) size
  exact ⟨s,mem,by rw [boundedPart_moving,boundedPart_moving,eq]⟩

end JetGeometry
