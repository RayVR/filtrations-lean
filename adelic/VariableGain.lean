import VariablePencil

/-!
# The gain from local filtrations with moving support

The inequality holds on the closed epigraph of height.
The two marked points give cone addition. Shrink both
weights to remove the quadratic terms from the discs.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open IsDedekindDomain Finset
open scoped House
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))
variable {I : ℕ → Finset (HeightOneSpectrum (𝓞 F))}
  {u : ℕ → HeightOneSpectrum (𝓞 F) → X.M.Filtration}
  {d : ℕ → ℝ} {l : ℝ} {T : X → ℝ}
  (pos : ∀ k, 0 ≤ d k) (rate : Tendsto d U (𝓝 l))
  (measure : ∀ {R ξ w}, IsDefinableApproximation R ξ w →
    Tendsto (fun k => d k * (X.lattices.pair (I k) (w k) (u k) / H(k)^2)) U (𝓝 (T ξ)))
include pos rate measure
variable (cont : Continuous T)
include cont

theorem variable_fibre {ι : Type} [Fintype ι] {b : ι → OnePoint (𝓞 F)} {s : 𝓞 F}
    {ν : ι ↪ OnePoint F} (integral : ∀ v, ν v = (b v).map (algebraMap _ F))
    {r : Option ι → ℝ≥0} (discs : PoleDiscs (Option.elim · (.some s) b) r)
    {z : ι → X} {c : ι → ℝ} (hz : ∀ i, HeightLE (z i) (c i)) (Λ : ℝ≥0) :
    let h := (hnFiltration ν z).fibre (s : F)
    l * lipschitzHeight Λ h - T h ≤
      ∑ i, (l * c i - (T (z i) + l * (Real.log (r i) / 2 * ‖z i‖ ^ 2))) -
        l * (Real.log (r none) / 2 * ‖h‖ ^ 2) := by
  let f (q : ι → X × ℝ) := (hnFiltration ν (fun i => (q i).1)).fibre (s : F)
  let γ (i : Option ι) := Real.log (r i) / 2
  let rhs (q : ι → X × ℝ) :=
    ∑ i, (l * (q i).2 - (T (q i).1 + l * (γ i * dist (q i).1 0 ^ 2))) -
      l * (γ none * dist (f q) 0 ^ 2)
  have bound (q) (hq : q ∈ Set.univ.pi fun _ => heightWitnesses X) :
      l * lipschitzHeight Λ (f q) - T (f q) ≤ rhs q := by
    simpa only [rhs,γ,f,CatZeroCone.norm_def] using
      variable_pencil pos rate measure integral discs (fun i => hq i trivial) Λ
  exact le_on_closure bound (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (x := fun i => (z i,c i))
    (mem_closure_pi.mpr fun i _ => HeightGeometry.height_iff_closure.mp (hz i))

theorem variable_gain (linear : ∀ (t : ℝ≥0) (y : X), T (t • y) = t * T y)
    {y z : X} {a b : ℝ} (hy : HeightLE y a) (hz : HeightLE z b) (Λ : ℝ≥0) :
    l * lipschitzHeight Λ (y ∔ z) + (T y + T z - T (y ∔ z)) ≤ l * (a+b) := by
  obtain ⟨r, ⟨discs⟩⟩ :
      ∃ r, Nonempty (PoleDiscs (K := F) (Option.elim · (.some 1) ![.some 0, .infty]) r) :=
    ⟨_, PoleDiscs.nonempty_of_injective (by simp [Function.Injective, Option.forall]) le_rfl
      (by simp [Option.forall, house])⟩
  let E := Real.log (r (some 0)) * ‖y‖ ^ 2 + Real.log (r (some 1)) * ‖z‖ ^ 2 +
    Real.log (r none) * ‖y ∔ z‖ ^ 2
  have small (t : ℝ) (ht : 0 < t) :
      l * lipschitzHeight Λ (y ∔ z) + (T y + T z - T (y ∔ z)) ≤
        l * (a+b) - l * E / 2 * t := by
    lift t to ℝ≥0 using ht.le
    have w : ∀ i : Fin 2, HeightLE (![t • y, t • z] i) (![t * a, t * b] i) := by
      intro i
      fin_cases i
      · simpa using hy.smul t
      · simpa using hz.smul t
    have law := variable_fibre pos rate measure cont
      (ν := ⟨![.some 0, .infty], by simp⟩) (by simp) discs w Λ
    simp [hnFiltration_fin_two,← smul_coneAdd,lipschitzHeight_smul,linear,
      CatZeroCone.norm_smul] at law
    apply le_of_mul_le_mul_left _ ht
    unfold E
    linear_combination law
  simpa using le_apply_zero small

end JetGeometry
