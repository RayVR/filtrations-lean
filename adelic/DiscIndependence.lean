import DiscDegrees
import LimitTransport

/-!
# The degree belongs to the disc

A second description of the same disc changes the coordinates
on the special fibre by an invertible affine transformation.
Thus it gives the same reduced degree.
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

/-- Two coordinates for one disc differ by a projective transformation
with invertible reduction. -/
theorem disc_transition (nb : b ≠ 0) (nd : d ≠ 0) (radius : ν b = ν d)
    (centre : ν (a-c) ≤ ν d) :
    ∃ (T : Matrix (Fin 2) (Fin 2) (𝓞 F)) (G : GL (Fin 2) F) (H : GL (Fin 2) 𝔽̄_[𝔭.p]),
      T.map incl = G.val ∧ T.map σ₀ = H.val ∧
      ∀ᶠ s in cofinite, affineLine a b nb s = affineLine c d nd (RationalMap.mobius G s) := by
  classical
  obtain ⟨u,v,w,hw,hu,hv,zu,_,zw⟩ := normalize_three 𝔭 b (a-c) d nd
  have nu : σ₀ u ≠ 0 := by simp [zu,radius,max_eq_right centre]
  have nw : σ₀ w ≠ 0 := by simp [zw,radius,max_eq_right centre]
  let T : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![u,v;0,w]
  have up : (T.map incl).det ≠ 0 := by
    simpa [T,Matrix.det_fin_two] using (mul_ne_zero
      (show incl u ≠ 0 by rw [hu]; exact mul_ne_zero hw (div_ne_zero nb nd)) hw)
  have down : (T.map σ₀).det ≠ 0 := by
    simpa [T,Matrix.det_fin_two] using mul_ne_zero nu nw
  let G := GeneralLinearGroup.mkOfDetNeZero _ up
  let H := GeneralLinearGroup.mkOfDetNeZero _ down
  have comp : ∀ᶠ s in cofinite, affineLine a b nb s =
      affineLine c d nd (RationalMap.mobius G s) := by
    filter_upwards [eventually_cofinite_ne OnePoint.infty] with s ne
    cases s with
    | infty => exact (ne rfl).elim
    | coe t =>
      have eq : RationalMap.mobius G t = ((incl u * t + incl v) / incl w : F) := by
        simp [G,T,RationalMap.mobius_apply,OnePoint.smul_some_eq_ite,hw]
      rw [eq,affineLine_finite,affineLine_finite,hu,hv]
      congr 1
      field_simp
      ring
  exact ⟨T,G,H,rfl,rfl,comp⟩

/-- A change of centre and scale on the same disc preserves the
reduced filtration up to an invertible change of coordinate. -/
theorem same_disc (nb : b ≠ 0) (nd : d ≠ 0) (radius : ν b = ν d)
    (centre : ν (a-c) ≤ ν d) (finite : Ω.HasFiniteDegree) :
    ∃ H : GL (Fin 2) 𝔽̄_[𝔭.p],
      𝔭.redBundleFiltration (Ω.pullback (affineLine a b nb)) =
        (𝔭.redBundleFiltration (Ω.pullback (affineLine c d nd))).pullback
          (RationalMap.mobius H) := by
  obtain ⟨T,G,H,up,down,comp⟩ := disc_transition 𝔭 nb nd radius centre
  refine ⟨H,?_⟩
  rw [limit_comp _ _ _ comp finite]
  exact limit_transport 𝔭 T G H up down (finite.pullback _)

/-- The degree after reduction depends on the disc alone. -/
theorem same_disc_degree (nb : b ≠ 0) (nd : d ≠ 0) (radius : ν b = ν d)
    (centre : ν (a-c) ≤ ν d) (finite : Ω.HasFiniteDegree) :
    (𝔭.redBundleFiltration (Ω.pullback (affineLine a b nb))).degree =
      (𝔭.redBundleFiltration (Ω.pullback (affineLine c d nd))).degree := by
  obtain ⟨H,eq⟩ := same_disc 𝔭 nb nd radius centre finite
  rw [eq]
  exact mobius_degree H (𝔭.parabolicDegree_le_redBundleFiltration
    (finite.pullback _) (s := fun _ : Empty => OnePoint.infty) (fun _ => by contradiction) 0).1

end JetGeometry
