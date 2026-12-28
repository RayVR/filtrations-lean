import ChartDegrees
import New.Lift.Pencil.Reduction

/-!
# A sum bound in the limit cone

Take representatives that attain the degree before reduction.
In each term the two reductions split that bound. A bounded
sequence records the part spent on the first reduction. Its
ultralimit leaves the rest available for the second.
-/

noncomputable section
open NumberField IsDedekindDomain Filter Topology ParabolicBundle
open LimitBundleFiltration FiltrationCone CatZeroCone CatZeroCone.Ultralimit
open MetricLatticeHom
open scoped NNReal

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A} (𝔭 : HeightOneSpectrum (𝓞 F)) {c : 𝓞 F}

/-- In two charts separated by multiplication by a nonunit, the
sum of the reduced degrees is at most the original degree. -/
theorem reduction_sum (nz : algebraMap (𝓞 F) F c ≠ 0) (vanish : 𝔭.toResidue c = 0)
    (finite : Ω.HasFiniteDegree) :
    (𝔭.redBundleFiltration Ω).degree +
      (𝔭.redBundleFiltration (Ω.pullback (scaleLine _ nz))).degree ≤ Ω.degree := by
  let r := A.reductionAt 𝔭
  let φ := scaleLine _ nz
  obtain ⟨ξ,D,rep,limit,bound⟩ := finite.degreeLE
  let X (i) : BundleFiltration (A.fibre 𝔭).M := (ξ i).map r.subbundleHom
  let Y (i) : BundleFiltration (A.fibre 𝔭).M :=
    ((ξ i).map (Subbundle.pullback φ)).map r.subbundleHom
  let b (i) := (X i).quotientDegree / (WeightCone.scale A i : ℝ)
  have split (i) : b i + (Y i).quotientDegree / (WeightCone.scale A i : ℝ) ≤ D i := by
    unfold b
    rw [← add_div]
    exact (div_le_div_of_nonneg_right (filtered_degrees r nz vanish (bound i).1)
      (by positivity)).trans (bound i).2
  have small : ∀ᶠ i in hyperfilter ℕ, ‖b i‖ ≤ Ω.degree + 1 := by
    filter_upwards [limit.eventually_le_const (lt_add_one _)] with i less
    have nneg : 0 ≤ b i := div_nonneg (BundleFiltration.quotientDegree_nonneg _) (by positivity)
    rw [Real.norm_of_nonneg nneg]
    exact (le_of_add_le_of_nonneg_left (split i)
      (div_nonneg (BundleFiltration.quotientDegree_nonneg _) (by positivity))).trans less
  let l := limUnder (hyperfilter ℕ) b
  have converges : Tendsto b (hyperfilter ℕ) (𝓝 l) :=
    (hyperfilter ℕ).tendsto_limUnder_of_norm_le small
  have first : (𝔭.redBundleFiltration Ω).DegreeLE l :=
    ⟨X,b,represents_mapUltralimit _ rep,converges,fun i =>
      ⟨r.hasFiniteDegreeSteps_map_subbundleHom (bound i).1,le_rfl⟩⟩
  have second : (𝔭.redBundleFiltration (Ω.pullback φ)).DegreeLE (Ω.degree-l) :=
    ⟨Y,fun i => D i - b i,
      represents_mapUltralimit _ (represents_mapUltralimit (Subbundle.pullback φ) rep),
      limit.sub converges,fun i => ⟨r.hasFiniteDegreeSteps_map_subbundleHom
        ((bound i).1.pullback φ),le_sub_iff_add_le'.mpr (split i)⟩⟩
  exact (add_le_add first.degree_le second.degree_le).trans_eq (add_sub_cancel ..)

end JetGeometry
