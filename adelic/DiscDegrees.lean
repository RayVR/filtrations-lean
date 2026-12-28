import DiscDeficits
import VaryingCoordinates

/-!
# Reduced degrees on the tree of discs

For any number field and finite prime, pull a finite-degree
limit bundle filtration back to a family of distinct closed
discs. The sum of the degrees after reduction is at most the
original degree. The family may have arbitrary depth and
branching. No finiteness assumption on the family is needed.
-/
open NumberField IsDedekindDomain Filter Topology ParabolicBundle
open LimitBundleFiltration FiltrationCone CatZeroCone CatZeroCone.Ultralimit
open IsDedekindDomain.HeightOneSpectrum
open scoped NNReal

open MetricLatticeHom
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "ν" => 𝔭.valuation F
local notation "σ₀" => 𝔭.toResidue
local notation "incl" => algebraMap (𝓞 F) F

variable {A : FiltrationCone F} {Ω : LimitBundleFiltration A}
  {ι : Type}

section Moving

variable (a b : ι → ℕ → F) (nz : ∀ i n, b i n ≠ 0)
  (diff : ∀ i j : ι, j ≠ i → ∀ᶠ n in hyperfilter ℕ,
    𝔭.valuation F (b i n) = 𝔭.valuation F (b j n) →
    𝔭.valuation F (b j n) < 𝔭.valuation F (a i n - a j n))

local notation "φ" i:max => (fun n => affineLine (a i n) (b i n) (nz i n))

include diff

/-- A finite family of moving discs, pairwise distinct along the ultrafilter,
shares the original degree. -/
theorem moving_sum [Fintype ι] (finite : Ω.HasFiniteDegree) :
    ∑ i, (𝔭.redBundleFiltration (varying (φ i) Ω)).degree ≤ Ω.degree := by
  let r := A.reductionAt 𝔭
  obtain ⟨ξ,D,rep,limit,bound⟩ := finite.degreeLE
  let X (i : ι) (n) : BundleFiltration (A.fibre 𝔭).M :=
    ((ξ n).map (Subbundle.pullback ((φ i) n))).map r.subbundleHom
  let d (i : ι) (n) := (X i n).quotientDegree / (WeightCone.scale A n : ℝ)
  have sep : ∀ᶠ n in hyperfilter ℕ, ∀ i j : ι, j ≠ i →
      ν (b i n) = ν (b j n) → ν (b j n) < ν (a i n - a j n) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases eq : j = i
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    exact (diff i j eq).mono fun _ lt _ => lt
  have split : ∀ᶠ n in hyperfilter ℕ, ∑ i, d i n ≤ D n := by
    filter_upwards [sep] with n h
    unfold d
    rw [← Finset.sum_div]
    exact (div_le_div_of_nonneg_right (filtered_discs 𝔭 r (fun i => a i n) (fun i => b i n)
      (fun i => nz i n) h (bound n).1) (by positivity)).trans (bound n).2
  have nneg (i : ι) (n) : 0 ≤ d i n :=
    div_nonneg (BundleFiltration.quotientDegree_nonneg _) (by positivity)
  let l (i : ι) := limUnder (hyperfilter ℕ) (d i)
  have converges (i : ι) : Tendsto (d i) (hyperfilter ℕ) (𝓝 (l i)) := by
    suffices small : ∀ᶠ n in hyperfilter ℕ, ‖d i n‖ ≤ Ω.degree + 1 from
      (hyperfilter ℕ).tendsto_limUnder_of_norm_le small
    filter_upwards [limit.eventually_le_const (lt_add_one _),split] with n less budget
    rw [Real.norm_of_nonneg (nneg i n)]
    exact (Finset.single_le_sum (f := fun j => d j n) (fun j _ => nneg j n)
      (Finset.mem_univ i)).trans (budget.trans less)
  have cost (i : ι) : (𝔭.redBundleFiltration (varying (φ i) Ω)).DegreeLE (l i) :=
    ⟨X i,d i,represents_mapUltralimit _ (represents_varying (φ i) rep),
      converges i,fun n => ⟨r.hasFiniteDegreeSteps_map_subbundleHom
        ((bound n).1.pullback ((φ i) n)),le_rfl⟩⟩
  exact (Finset.sum_le_sum fun i _ => (cost i).degree_le).trans
    (le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => converges i) limit split)

/-- Arbitrary families of distinct moving discs also have bounded total degree. -/
theorem summable_moving (finite : Ω.HasFiniteDegree) :
    Summable (fun i => (𝔭.redBundleFiltration (varying (φ i) Ω)).degree) ∧
      (∑' i, (𝔭.redBundleFiltration (varying (φ i) Ω)).degree) ≤ Ω.degree := by
  let d (i) := (𝔭.redBundleFiltration (varying (φ i) Ω)).degree
  have bound (s : Finset ι) : ∑ i ∈ s, d i ≤ Ω.degree := by
    rw [← Finset.sum_coe_sort]
    exact moving_sum 𝔭 (fun i : s => a i) (fun i : s => b i) (fun i => nz i)
      (fun i j ne => diff i j (mt Subtype.ext ne)) finite
  have summ := summable_of_sum_le (f := d) (fun _ => degree_nonneg _) bound
  exact ⟨summ,summ.tsum_le_of_sum_le bound⟩

end Moving

variable
  (a b : ι → F) (nz : ∀ i, b i ≠ 0)
  (diff : ∀ i j : ι, j ≠ i → 𝔭.valuation F (b i) = 𝔭.valuation F (b j) →
    𝔭.valuation F (b j) < 𝔭.valuation F (a i - a j))

local notation "φ" i:max => affineLine (a i) (b i) (nz i)

include diff

/-- A finite set of distinct discs shares the original degree. -/
theorem disc_sum [Fintype ι] (finite : Ω.HasFiniteDegree) :
    ∑ i, (𝔭.redBundleFiltration (Ω.pullback (φ i))).degree ≤ Ω.degree := by
  exact moving_sum 𝔭 (fun i _ => a i) (fun i _ => b i) (fun i _ => nz i)
    (fun i j ne => Eventually.of_forall fun _ => diff i j ne) finite

/-- The reduced degrees on any family of distinct discs form a summable family.
Only finitely many can exceed any fixed positive threshold. -/
theorem summable_discs (finite : Ω.HasFiniteDegree) :
    Summable (fun i => (𝔭.redBundleFiltration (Ω.pullback (φ i))).degree) ∧
      (∑' i, (𝔭.redBundleFiltration (Ω.pullback (φ i))).degree) ≤ Ω.degree := by
  exact summable_moving 𝔭 (fun i _ => a i) (fun i _ => b i) (fun i _ => nz i)
    (fun i j ne => Eventually.of_forall fun _ => diff i j ne) finite

end JetGeometry
