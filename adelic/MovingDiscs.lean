import DiscIndependence

/-!
# Moving discs up to equality along the ultrafilter

Two sequences represent the same moving disc when the radii
agree and the centres lie in a common disc along the ultrafilter.
Their special fibres differ by a varying projective coordinate
change. Inequivalent sequences share one degree bound.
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

variable {A : FiltrationCone F} {Ω : LimitBundleFiltration A} {a b c d : ℕ → F}
  (nb : ∀ n, b n ≠ 0) (nd : ∀ n, d n ≠ 0)

local notation "mv" x:max y:max h:max => (fun n => affineLine (x n) (y n) (h n))
open MetricLatticeHom


/-- Equality of discs along the ultrafilter suffices to transport the reductions. -/
theorem moving_transport
    (same : ∀ᶠ n in hyperfilter ℕ, ν (b n) = ν (d n) ∧ ν (a n-c n) ≤ ν (d n))
    (finite : Ω.HasFiniteDegree) :
    ∃ H : ℕ → GL (Fin 2) 𝔽̄_[𝔭.p],
      𝔭.redBundleFiltration (varying (mv a b nb) Ω) =
        varying (fun n => RationalMap.mobius (H n))
          (𝔭.redBundleFiltration (varying (mv c d nd) Ω)) := by
  classical
  obtain ⟨ξ,_,rep,_,bound⟩ := finite.degreeLE
  let r := A.reductionAt 𝔭
  let X (n) := (ξ n).map (Subbundle.pullback ((mv a b nb) n))
  let Y (n) := (ξ n).map (Subbundle.pullback ((mv c d nd) n))
  have stage (n : ℕ) : ∃ H : GL (Fin 2) 𝔽̄_[𝔭.p],
      ν (b n) = ν (d n) ∧ ν (a n-c n) ≤ ν (d n) →
        (X n).map r.subbundleHom =
          ((Y n).map r.subbundleHom).map (Subbundle.pullback (RationalMap.mobius H)) := by
    by_cases h : ν (b n) = ν (d n) ∧ ν (a n-c n) ≤ ν (d n)
    · obtain ⟨T,G,H,up,down,comp⟩ := disc_transition 𝔭 (nb n) (nd n) h.1 h.2
      have eq : X n = (Y n).map (Subbundle.pullback (RationalMap.mobius G)) :=
        RealFiltration.ext fun t => pullback_comp _ _ _ comp ((bound n).1.stepsIn t)
      refine ⟨H,fun _ => ?_⟩
      rw [eq]
      exact filtration_transport r T G H up down ((bound n).1.pullback _)
    exact ⟨1,fun hh => (h hh).elim⟩
  choose H eq using stage
  have left := represents_mapUltralimit r.subbundleHom (represents_varying (mv a b nb) rep)
  have right := represents_varying (X := A.LimitFibre 𝔭) (fun n => RationalMap.mobius (H n))
    (represents_mapUltralimit r.subbundleHom (represents_varying (mv c d nd) rep))
  refine ⟨H,?_⟩
  exact (left.congr (same.mono eq)).unique right fun _ => rfl

/-- The reduced degree depends only on the moving disc. -/
theorem moving_invariance
    (same : ∀ᶠ n in hyperfilter ℕ, ν (b n) = ν (d n) ∧ ν (a n-c n) ≤ ν (d n))
    (finite : Ω.HasFiniteDegree) :
    (𝔭.redBundleFiltration (varying (mv a b nb) Ω)).degree =
      (𝔭.redBundleFiltration (varying (mv c d nd) Ω)).degree := by
  classical
  obtain ⟨H,eq⟩ := moving_transport 𝔭 nb nd same finite
  rw [eq]
  have fin := (degreeLE_iff.mp (varying_degree_le (mv c d nd) (fun _ => rfl) finite)).1
  have red := (𝔭.parabolicDegree_le_redBundleFiltration fin (s := fun _ : Empty => OnePoint.infty)
    (fun _ => by contradiction) 0).1
  exact (varying_degree (fun n => RationalMap.mobius (H n))
    (fun n => RationalMap.mobius (H n)⁻¹) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Eventually.of_forall fun _ => by simp) red).2

/-- If one moving chart accounts for the full degree, the reduced degree is
known exactly at every other moving chart. -/
theorem full_disc
    (good : (𝔭.redBundleFiltration (varying (mv c d nd) Ω)).degree = Ω.degree)
    (finite : Ω.HasFiniteDegree) :
    let same := ∀ᶠ n in hyperfilter ℕ, ν (b n) = ν (d n) ∧ ν (a n-c n) ≤ ν (d n)
    (same → (𝔭.redBundleFiltration (varying (mv a b nb) Ω)).degree = Ω.degree) ∧
    (¬ same → (𝔭.redBundleFiltration (varying (mv a b nb) Ω)).degree = 0) := by
  classical
  refine ⟨fun h => (moving_invariance 𝔭 nb nd h finite).trans good,fun ne => ?_⟩
  have diff := Ultrafilter.eventually_not.mpr ne
  let s : Bool → ℕ → F := fun i => if i then a else c
  let t : Bool → ℕ → F := fun i => if i then b else d
  have nz (i : Bool) (n) : t i n ≠ 0 := by cases i; exact nd n; exact nb n
  have sep : ∀ i j : Bool, j ≠ i → ∀ᶠ n in hyperfilter ℕ,
      ν (t i n) = ν (t j n) → ν (t j n) < ν (s i n - s j n) := by
    intro i j neji
    filter_upwards [diff] with n apart
    have lt (eq : ν (b n) = ν (d n)) : ν (d n) < ν (a n-c n) :=
      lt_of_not_ge fun h => apart ⟨eq,h⟩
    cases i <;> cases j <;> simp only [s,t,ite_false,ite_true,Bool.false_eq_true] <;> try contradiction
    · intro eq
      rw [← eq,Valuation.map_sub_swap]
      exact lt eq.symm
    exact lt
  have budget := moving_sum 𝔭 s t nz sep finite
  rw [Fintype.sum_bool] at budget
  exact le_antisymm ((le_sub_iff_add_le.mpr budget).trans (sub_nonpos.mpr good.ge)) (degree_nonneg _)

end JetGeometry
