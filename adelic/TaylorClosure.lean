import BundleEmbedding
import TaylorCurve

/-!
# Recovery of Taylor curves on arbitrary sets of points

Full norm is necessary only on the sequence used to prove
membership in the closed cone. The reconstruction can then use
any sequence of distinct projective points over the number field.
-/

noncomputable section
open NumberField Filter Topology ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a : κ → DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {s : ℕ ↪ 𝓞 F} {Ω : LimitBundleFiltration A}

/-- A solution in the profile ball belongs to the closed cone
as soon as infinitely many integral centres attain full norm. -/
theorem taylor_mem (many : ∀ j, A.HasFullNorm a (P.chart (s j) ∘ W))
    (meets : Ω.MeetsConditions (fun q y b => IsLocalDegreeCondition P a W q b y)
      (P.orbitDegreeBound a)) (short : ‖Ω‖ ≤ profileNorm a) : Ω ∈ hnClosure A := by
  obtain ⟨r,pos,gaps⟩ := P.exists_hasSmallGaps (many 0).isCompactlySupported
  let p := s.trans (Function.Embedding.mk OnePoint.some OnePoint.coe_injective)
  let x := fun j => A.digitPoint a (P.chart (s j) ∘ W)
  have lim := recover (s := p) (x := x) pos (fun j => (many j).norm_eq)
    (fun j => taylor_test (many j) gaps) meets short
  exact mem_hnClosure_of_limit (I := fun n => Fin (n+1))
    (fun n => markedPointEmbedding (block p n).injective)
    (fun n j => r • x (n+j)) (fun n => (Fintype.card (Fin (n+1)) * r)⁻¹) lim

/-- An arbitrary set of distinct points suffices to recover the
public linear jet curve. Its samples can lie outside the integers. -/
theorem jet_reconstruction {c : κ → DigitProfile} {V : SampleSpace → κ ⊕ κ → 𝓞 F}
    (curve : IsJetCurve a c V Ω) (u : ℕ ↪ OnePoint F) :
    Ω ∈ hnClosure A ∧ Tendsto (fun n : ℕ =>
      meanHNFiltration (fun j : Fin ((n+1)^2) => Ω.fibre (u j)) (Fin.valEmbedding.trans u)
        (((n+1 : ℕ) : ℝ≥0)⁻¹)) atTop (𝓝 Ω) := by
  let v : ℕ ↪ 𝓞 F := ⟨Nat.cast,Nat.cast_injective⟩
  have member := taylor_mem (P := linearPolynomialCoords κ) (s := v) (W := V)
    (a := Sum.elim a c) (fun j => curve.full (v j)) curve.toMeetsConditions curve.norm_eq.le
  exact ⟨member,(sparse_reconstruction (X := A) (by
    intro I _ ν z s off t le
    exact adelic_full_contact z off le) u).mp member⟩

end JetGeometry
