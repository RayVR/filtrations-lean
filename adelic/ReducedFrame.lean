import FrameCriterion
import MovingDiscs

/-!
# Exact reduced degree on the projective orbit

Start with a finite filtration degree that survives reduction.
A projective frame preserves this degree exactly when it fixes
the unit disc, provided the degree is positive. Otherwise the
degree of the reduction is zero.
-/
open NumberField IsDedekindDomain Filter Topology ParabolicBundle
open LimitBundleFiltration FiltrationCone CatZeroCone CatZeroCone.Ultralimit
open IsDedekindDomain.HeightOneSpectrum
open scoped NNReal

open Matrix
open scoped MatrixGroups
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "ν" => 𝔭.valuation F
local notation "σ₀" => 𝔭.toResidue
local notation "incl" => algebraMap (𝓞 F) F

variable {A : FiltrationCone F} {Ω : LimitBundleFiltration A} {a b c d : F}

local notation "Frame" => GL (Fin 2) F


/-- The standard affine chart is the identity on finite-degree filtrations. -/
theorem standard_chart (finite : Ω.HasFiniteDegree) :
    Ω.pullback (affineLine 0 1 one_ne_zero) = Ω := by
  let f := affineLine (0:F) 1 one_ne_zero
  have eq (s : OnePoint F) : f s = s := by
    classical
    cases s with
    | infty => simp [f,affineLine,RationalMap.mobius_apply,OnePoint.smul_infty_eq_ite]
    | coe x => simp [f]
  exact (limit_comp f f f (Eventually.of_forall fun s => by rw [eq (f s)]) finite).trans
    (pullback_inverse f f (Eventually.of_forall fun s => by rw [eq,eq]) finite)

/-- At a prime of good reduction every other disc has degree zero. -/
theorem affine_reduction (a b : F) (nb : b ≠ 0) (finite : Ω.HasFiniteDegree)
    (good : (𝔭.redBundleFiltration Ω).degree = Ω.degree) :
    let D := (𝔭.redBundleFiltration (Ω.pullback (affineLine a b nb))).degree
    (ν b = 1 ∧ ν a ≤ 1 → D = Ω.degree) ∧ (¬ (ν b = 1 ∧ ν a ≤ 1) → D = 0) := by
  have base : (𝔭.redBundleFiltration (Ω.pullback (affineLine 0 1 one_ne_zero))).degree =
      Ω.degree := by rw [standard_chart finite,good]
  have h := full_disc 𝔭 (a := fun _ => a) (b := fun _ => b) (c := fun _ => 0)
    (d := fun _ => 1) (fun _ => nb) (fun _ => one_ne_zero) base finite
  simpa only [sub_zero,map_one,Filter.eventually_const] using! h

/-- The determinant and the largest entry of a projective matrix determine
the reduced degree. This holds for a filtration of any finite degree. -/
theorem frame_reduction (G : Frame) (finite : Ω.HasFiniteDegree)
    (good : (𝔭.redBundleFiltration Ω).degree = Ω.degree) :
    let D := (𝔭.redBundleFiltration (Ω.pullback (RationalMap.mobius G))).degree
    (integralFrame 𝔭 G → D = Ω.degree) ∧ (¬ integralFrame 𝔭 G → D = 0) := by
  obtain ⟨T,H,J,up,down,row⟩ := frame_row 𝔭 G
  obtain ⟨low,nw,comp⟩ := affine_factor G H row
  let B := G * H⁻¹
  let φ := affineLine (B 0 1 / B 1 1) (B 0 0 / B 1 1) nw
  have deg : (𝔭.redBundleFiltration (Ω.pullback (RationalMap.mobius G))).degree =
      (𝔭.redBundleFiltration (Ω.pullback φ)).degree := by
    rw [limit_comp _ _ _ (Eventually.of_forall comp) finite,
      limit_transport 𝔭 T H J up down (finite.pullback _)]
    exact mobius_degree J (𝔭.parabolicDegree_le_redBundleFiltration
      (finite.pullback _) (s := fun _ : Empty => OnePoint.infty) (fun _ => by contradiction) 0).1
  have criterion := (bounded_equiv 𝔭 G H T J up down).trans (upper_criterion 𝔭 B low)
  have exactDegree := affine_reduction 𝔭 (B 0 1 / B 1 1) _ nw finite good
  exact ⟨fun h => deg.trans (exactDegree.1 (criterion.mp h)),
    fun h => deg.trans (exactDegree.2 (mt criterion.mpr h))⟩

end JetGeometry
