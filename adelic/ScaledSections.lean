import New.ModP.ParabolicBundle.Reduction

/-!
# Change of variable T ↦ cT

The substitution multiplies coefficient i by c^i. Compare
values at all finite points to avoid a change of indices
between two copies of the same space of binary forms.
-/
noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone Matrix OnePoint
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {K : Type} [Field K] {c : K}

/-- The map in the second chart, before reduction. -/
def scaleLine (c : K) (nz : c ≠ 0) : RationalMap K :=
  .mobius (GeneralLinearGroup.mkOfDetNeZero !![c,0;0,1] (by simp [Matrix.det_fin_two,nz]))

@[simp] theorem scaleLine_degree (nz : c ≠ 0) : (scaleLine c nz).degree = 1 := rfl

@[simp] theorem scaleLine_finite (nz : c ≠ 0) (s : K) :
    scaleLine c nz s = (c*s : K) := by
  classical
  simp [scaleLine,RationalMap.mobius_apply,smul_some_eq_ite]

@[simp] theorem scaleLine_infty (nz : c ≠ 0) : scaleLine c nz .infty = .infty := by
  classical
  simp [scaleLine,RationalMap.mobius_apply,smul_infty_eq_ite]

variable [Infinite K] {M : RankModule K}

omit [Infinite K] in
private theorem evaluate_diag (s : K) (n : ℕ) :
    jetRow (.some s) n 0 * diagonal (fun i : Fin n => c ^ i.val) =
      jetRow (.some (c*s)) n 0 := by
  ext i j
  simp [Matrix.mul_diagonal,jetRow_apply,Polynomial.coeff_zero_eq_eval_zero,mul_pow,mul_comm]

/-- Every scaled section is a section in the second chart. -/
theorem scale_sections (nz : c ≠ 0) (x : Subbundle M) (n : ℕ) :
    (x.sections n).map (diagonal fun i => c ^ i.val) ≤
      (Subbundle.pullback (scaleLine c nz) x).sections n := by
  let φ := scaleLine c nz
  have eq : span ((x.sections n).map (diagonal fun i => c ^ i.val)) =
      span ((x.sections n).map (φ.substitutionMatrix n)) := by
    refine span_congr ((eventually_cofinite_ne OnePoint.infty).mono fun s ne => ?_)
    rw [valuesAt_map_substitutionMatrix]
    cases s with
    | infty => exact (ne rfl).elim
    | coe s =>
      rw [Sub.valuesAt,Sub.map_map,evaluate_diag]
      simp [φ]
  apply (gc_span_sections n _ _).mp
  rw [eq]
  exact (span_mono (map_substitutionMatrix_sections_le ..)).trans (span_sections_le ..)

end JetGeometry
