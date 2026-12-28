import FrameFactors
import EscapingDisc

/-!
# An obstruction to recovery from fixed projective coordinates

Over any number field, a limit filtration of positive degree
can have reduced degree zero in every fixed projective frame
at every finite prime. A single moving frame recovers the
original filtration. At the chosen prime only its class of
moving discs has positive degree.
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

/-- Every fixed projective frame has the same reduced degree as an affine chart. -/
theorem frame_degree (γ : GL (Fin 2) F) (finite : Ω.HasFiniteDegree) :
    ∃ (a b : F) (nb : b ≠ 0),
      (𝔭.redBundleFiltration (Ω.pullback (RationalMap.mobius γ))).degree =
        (𝔭.redBundleFiltration (Ω.pullback (affineLine a b nb))).degree := by
  obtain ⟨T,G,H,up,down,row⟩ := frame_row 𝔭 γ
  obtain ⟨_,nw,comp⟩ := affine_factor γ G row
  let B := γ * G⁻¹
  refine ⟨B 0 1 / B 1 1,B 0 0 / B 1 1,nw,?_⟩
  rw [limit_comp _ _ _ (Eventually.of_forall comp) finite,
    limit_transport 𝔭 T G H up down (finite.pullback _)]
  exact mobius_degree H (𝔭.parabolicDegree_le_redBundleFiltration
    (finite.pullback _) (s := fun _ : Empty => OnePoint.infty) (fun _ => by contradiction) 0).1

/-- Fixed frames miss the whole degree. A moving frame recovers it, and the
class of moving discs on which the reduction has positive degree is unique. -/
theorem projective_escape :
    ∃ (A : FiltrationCone F) (Ω Ψ : LimitBundleFiltration A) (d : ℕ → F) (nd : ∀ n, d n ≠ 0),
      Ω.HasFiniteDegree ∧ Ψ.HasFiniteDegree ∧
      (𝔭.redBundleFiltration Ω).degree = Ω.degree ∧
      Ψ.degree = Ω.degree ∧ Ψ.degree = (𝔭.p : ℝ) - 1 ∧ 0 < Ψ.degree ∧
      varying (fun n => affineLine 0 _ (nd n)) Ψ = Ω ∧
      (∀ (P : HeightOneSpectrum (𝓞 F)) (γ : GL (Fin 2) F),
        (P.redBundleFiltration (Ψ.pullback (RationalMap.mobius γ))).degree = 0) ∧
      ∀ (u w : ℕ → F) (nw : ∀ n, w n ≠ 0),
        let D := (𝔭.redBundleFiltration (varying (fun n => affineLine (u n) _ (nw n)) Ψ)).degree
        (D = 0 ∨ D = Ψ.degree) ∧
        (0 < D ↔ ∀ᶠ n in hyperfilter ℕ, ν (w n) = ν (d n) ∧ ν (u n) ≤ ν (d n)) := by
  obtain ⟨A,_,_,Ω,_,_,_,curve,_,deg,_,_,good,_⟩ := same_distances 𝔭
  have pos : (1 : ℝ) < 𝔭.p := by exact_mod_cast 𝔭.prime_p.one_lt
  have finite := curve.toMeetsConditions.finite
  obtain ⟨Ψ,d,nd,fin,eq,recovers,zero,unique⟩ :=
    escaping_disc 𝔭 finite ((sub_pos.mpr pos).trans_eq deg.symm) good
  refine ⟨A,Ω,Ψ,d,nd,finite,fin,good,eq,eq.trans deg,
    (sub_pos.mpr pos).trans_eq (eq.trans deg).symm,recovers,fun P γ => ?_,unique⟩
  obtain ⟨u,w,nw,h⟩ := frame_degree P γ fin
  exact h.trans (zero P u w nw)

end JetGeometry
