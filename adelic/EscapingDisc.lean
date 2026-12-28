import MovingDiscs
import InvisibleDegree

/-!
# One moving disc accounts for the missing degree

The inverse dilations recover the original filtration. At a
prime of good reduction the corresponding moving disc carries
the entire degree. Every inequivalent moving disc has degree zero.
-/
open NumberField IsDedekindDomain Filter Topology ParabolicBundle
open LimitBundleFiltration FiltrationCone CatZeroCone CatZeroCone.Ultralimit
open IsDedekindDomain.HeightOneSpectrum
open scoped NNReal

open BundleFiltration MetricLatticeHom
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "ν" => 𝔭.valuation F
local notation "σ₀" => 𝔭.toResidue
local notation "incl" => algebraMap (𝓞 F) F

variable {A : FiltrationCone F} {Ω : LimitBundleFiltration A}

/-- For a positive-degree input with good reduction at one prime, the
dilated filtration has a unique class of moving discs with positive
degree at that prime. Every fixed disc has degree zero at every prime. -/
theorem escaping_disc (finite : Ω.HasFiniteDegree) (pos : 0 < Ω.degree)
    (good : (𝔭.redBundleFiltration Ω).degree = Ω.degree) :
    ∃ (Ψ : LimitBundleFiltration A) (d : ℕ → F) (nd : ∀ n, d n ≠ 0),
      Ψ.HasFiniteDegree ∧ Ψ.degree = Ω.degree ∧
      varying (fun n => affineLine 0 _ (nd n)) Ψ = Ω ∧
      (∀ (P : HeightOneSpectrum (𝓞 F)) (a b : F) (nb : b ≠ 0),
        (P.redBundleFiltration (Ψ.pullback (affineLine a b nb))).degree = 0) ∧
      ∀ (a b : ℕ → F) (nb : ∀ n, b n ≠ 0),
        let D := (𝔭.redBundleFiltration (varying (fun n => affineLine (a n) _ (nb n)) Ψ)).degree
        (D = 0 ∨ D = Ψ.degree) ∧
        (0 < D ↔ ∀ᶠ n in hyperfilter ℕ, ν (b n) = ν (d n) ∧ ν (a n) ≤ ν (d n)) := by
  obtain ⟨c,fin,eq,_,_,_,back,zero⟩ := escape finite
  let Ψ := varying (fun n => scaleLine _ (c n).ne_zero) Ω
  let d (n : ℕ) := (c n : F)⁻¹
  have nd (n : ℕ) : d n ≠ 0 := inv_ne_zero (c n).ne_zero
  have recover : varying (fun n => affineLine 0 _ (nd n)) Ψ = Ω := back
  have live : (𝔭.redBundleFiltration (varying (fun n => affineLine 0 _ (nd n)) Ψ)).degree =
      Ψ.degree := by rw [recover,good]; exact eq.symm
  refine ⟨Ψ,d,nd,fin,eq,recover,fun P a b nb =>
    (zero P a b nb).degree_le.antisymm (degree_nonneg _),fun a b nb => ?_⟩
  have classif := full_disc 𝔭 (a := a) (c := fun _ => 0) nb
    nd live fin
  simp only [sub_zero] at classif
  have positive : 0 < Ψ.degree := pos.trans_eq eq.symm
  by_cases same : ∀ᶠ n in hyperfilter ℕ, ν (b n) = ν (d n) ∧ ν (a n) ≤ ν (d n)
  · exact ⟨Or.inr (classif.1 same),iff_of_true (positive.trans_eq (classif.1 same).symm) same⟩
  exact ⟨Or.inl (classif.2 same),iff_of_false (not_lt_of_ge (classif.2 same).le) same⟩

end JetGeometry
