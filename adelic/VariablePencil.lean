import ScaledHeight

/-!
# A pencil with variable finite support

In the pencil inequality of New.Lift.FibreHeight.Main the
constant depends on the discs. It is uniform in the finite
set of primes and in the local filtrations. Thus both may
vary before the limit. A second scale retains the inequality
even when the height coefficient vanishes.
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

theorem variable_pencil {ι : Type} [Fintype ι] {b : ι → OnePoint (𝓞 F)} {s : 𝓞 F}
    {ν : ι ↪ OnePoint F} (integral : ∀ v, ν v = (b v).map (algebraMap _ F))
    {r : Option ι → ℝ≥0} (discs : PoleDiscs (Option.elim · (.some s) b) r)
    {z : ι → X} {c : ι → ℝ} (hz : ∀ i, (z i,c i) ∈ heightWitnesses X) (Λ : ℝ≥0) :
    let h := (hnFiltration ν z).fibre (s : F)
    l * lipschitzHeight Λ h - T h ≤
      ∑ i, (l * c i - (T (z i) + l * (Real.log (r i) / 2 * ‖z i‖ ^ 2))) -
        l * (Real.log (r none) / 2 * ‖h‖ ^ 2) := by
  intro h
  have off : ↑(s : F) ∉ Set.range ν := fun ⟨i,eq⟩ => Option.some_ne_none i <| discs.injective <|
    Option.map_injective RingOfIntegers.coe_injective ((integral i).symm.trans eq)
  choose R w approx low using hz
  let f := fun k => (harderNarasimhanFiltration ν (w · k)).fibre (s : F)
  have app : IsDefinableApproximation _ h f := .fibre_hnFiltration off approx
  obtain ⟨C,cap⟩ := discs.exists_height_fibre_harderNarasimhanFiltration_le X.toAdelicModel integral off
  let charge (a : ℝ) (v : ℕ → X.M.Filtration) (k : ℕ) :=
    X.lattices.pair (I k) (v k) (u k) + a * ‖v k‖ ^ 2
  have cost (a : ℝ) {R ξ v} (hv : IsDefinableApproximation R ξ v) :
      Tendsto (fun k => d k * (charge a v k / H(k)^2)) U
        (𝓝 (T ξ + l * (a * ‖ξ‖ ^ 2))) := by
    refine ((measure hv).add (rate.mul (hv.tendsto_norm_sq.const_mul a))).congr fun k => ?_
    unfold charge
    ring
  let γ (i : Option ι) := Real.log (r i) / 2
  let e : ℝ := Fintype.card (Option ι) * ∑ i, (R i : ℝ)
  let err (k : ℕ) := charge (-γ none) f k - ∑ i : ι, charge (γ i) (w i) k +
    e * H(k) * (C + Real.log (e * H(k)))
  have law (k) : X.height (f k) ≤ ∑ i, X.height (w i k) + err k := by
    have atK := cap (fun i => (approx i).hasIntegerJumps k) (fun i => (approx i).stepsIn k)
      (I k) (u k)
    have degree : Fintype.card (Option ι) * (∑ i, k.factorial * R i :) = e * H(k) := by
      simp only [e, ← mul_sum]
      push_cast
      ring
    simp only [degree,sum_sub_distrib] at atK
    simp only [f,err,charge,sum_add_distrib,γ]
    linarith only [atK]
  have lim := ((cost (-γ none) app).sub
    (tendsto_finsetSum univ fun (i : ι) _ => cost (γ i) (approx i))).add
      (rate.mul (tendsto_mul_add_log_div_factorial_sq e C))
  have use := scaled_height_limit app low law pos rate
    (by simpa only [err,add_div,sub_div,sum_div,mul_add,mul_sub,mul_sum] using lim) Λ
  simp only [γ,sum_sub_distrib,mul_sum] at use ⊢
  linarith only [use]

end JetGeometry
