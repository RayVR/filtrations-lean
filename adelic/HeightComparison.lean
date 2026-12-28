import DegreeFreedom
import New.Lift.Height.Lipschitz

/-!
# A bound for one output coordinate controls integral filtrations

A uniform additive error occurs once per integer level.
The estimate also keeps the correction at the full subspace.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology Set FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] {A B : FiltrationCone F}
  {f : A.M.Hom B.M} {R : ℕ} {ξ : A} {w : ℕ → A.M.Filtration}
local notation "U" => hyperfilter ℕ
variable {ρ C c c' : ℝ} {Λ : ℝ≥0}
local notation "Mark" => (Discrete.PartitionProfile × ℝ)

def UnitLower (A B : FiltrationCone F) (ρ C : ℝ) : Prop :=
  ∀ {H J : Type} [Fintype H] [Fintype J] (s : J → Mark)
    (q : Matrix H J (𝓞 F)) (p : Matrix Unit J (𝓞 F)),
    ρ * unitValue A.toAdelicModel s q p ≤ unitValue B.toAdelicModel s q p + C

theorem UnitLower.subspace (h : UnitLower A B ρ C)
    (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f)
    {X : A.M.Sub Unit} (hx : IsDefinableFrom A.steps X) :
    ρ * A.boxDeg 0 X ≤ B.boxDeg 0 (f.app X) + C := by
  obtain ⟨u,rfl⟩ := as_image hx
  rw [PreservesMarks.images hf]
  exact h u.label u.eqn u.out

theorem UnitLower.height (h : UnitLower A B ρ C)
    (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f)
    {y : A.M.Filtration} (hy : y.HasIntegerJumps R)
    (steps : y.StepsIn {X | IsDefinableFrom A.steps X}) :
    B.height (y.map f.subspaceHom) ≤ ρ * A.height y +
      R * (2 * C + B.boxDeg 0 (⊤ : B.M.Sub Unit) - ρ * A.boxDeg 0 (⊤ : A.M.Sub Unit)) := by
  have m := hy.map f.subspaceHom
  have s : ∀ j : ℕ,
      ρ * A.boxDeg 0 (y.step (R - (j:ℝ))) ≤
        B.boxDeg 0 ((y.map f.subspaceHom).step (R - (j:ℝ))) + C :=
    fun j => h.subspace hf (steps _)
  have l := Finset.sum_le_sum (s := Finset.range (R+R)) (fun j _ => s j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Nat.cast_add] at l
  unfold AdelicModel.height
  rw [lovasz_eq_sum_of_mem_Icc (R := R) (S := R) m.step_ceil m.isBounded B.boxDeg_bot,
    lovasz_eq_sum_of_mem_Icc (R := R) (S := R) hy.step_ceil hy.isBounded A.boxDeg_bot]
  linarith only [l]

theorem map_approximation (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f)
    (h : IsDefinableApproximation (A := A) R ξ w) :
    IsDefinableApproximation (A := B) R (f.subspaceHom.mapUltralimit ξ) fun k => (w k).map f.subspaceHom where
  toIsIntegralApproximation := h.toIsIntegralApproximation.map f.subspaceHom
  stepsIn k t := PreservesMarks.definable hf (h.stepsIn k t)

end HeightGeometry.Tower
