import BlockDimensions

/-!
# One change of coordinates for the sections in all charts

Use the inverses of the charts to express each column as a
polynomial in the original variable. After substitution in a
chart, clear the denominators in each relative coordinate.
The product of their e-th powers is common to all columns.
-/
noncomputable section
open Polynomial ParabolicBundle RankModule ValuedModule MetricLattice Subbundle Filter Topology Matrix
namespace JetGeometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O K k : Type} [CommRing O] [Field K] [Algebra O K] [Field k] {e : ℕ}
  {α : Type} [LinearOrder α] {g : ι → α} {M : RankModule K} {N : RankModule k} {σ : O →+* k}

/-- The coordinate T ↦ bT+a. -/
def affineLine (a b : K) (nz : b ≠ 0) : RationalMap K :=
  .mobius (GeneralLinearGroup.mkOfDetNeZero !![b,a;0,1] (by simp [Matrix.det_fin_two,nz]))

@[simp] theorem affineLine_degree (a b : K) (nz : b ≠ 0) :
    (affineLine a b nz).degree = 1 := rfl

@[simp] theorem affineLine_finite (a b : K) (nz : b ≠ 0) (s : K) :
    affineLine a b nz s = (b*s + a : K) := by
  classical
  simp [affineLine,RationalMap.mobius_apply,OnePoint.smul_some_eq_ite]

/-- The columns before any specialization. -/
def inverseColumns (e : ℕ) (a b : ι → K) :=
  columnMatrix e (fun j => 1 / b j) (fun j => -a j / b j) (fun _ => (1 : K))

variable [Infinite K]

/-- After multiplication by the common denominator, each column gives the
substitution into the original column. -/
theorem affine_sections (a b : ι → K) (nz : ∀ j, b j ≠ 0) (i : ι)
    (he : 0 < e) (u v w : ι → K) (hw : ∀ j, w j ≠ 0)
    (hu : ∀ j, u j = w j * (b i / b j))
    (hv : ∀ j, v j = w j * ((a i - a j) / b j)) (x : Subbundle M) :
    ((x.sections (Fintype.card ι * e)).comap (inverseColumns e a b)).map
      (columnMatrix e u v w) ≤
      (Subbundle.pullback (affineLine (a i) (b i) (nz i)) x).sections (Fintype.card ι * e) := by
  let n := Fintype.card ι * e
  let φ := affineLine (a i) (b i) (nz i)
  let D := ∏ j, w j ^ e
  let L := x.sections n
  let E := inverseColumns e a b
  have hnz : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hw j)
  have base : (L.comap E).map E ≤ L :=
    Sub.map_le_iff_forall_onTuples_mem.mpr fun _ h => Sub.mem_comap.mp h
  have row (s : K) :
      jetRow (.some s) n 0 * columnMatrix e u v w =
        D • (jetRow (.some (b i*s+a i)) n 0 * E) := by
    ext t p
    cases t
    unfold n E inverseColumns
    rw [Matrix.smul_apply,smul_eq_mul,eval_columns,eval_columns]
    have eq : (fun j => u j*s + v j) =
        fun j => w j * (1/b j * (b i*s+a i) + -a j/b j) := by
      funext j
      rw [hu,hv]
      ring
    rw [eq,column_scale he]
  apply (gc_span_sections _ _ _).mp
  refine le_trans (span_le_span ?_)
    ((span_mono (map_substitutionMatrix_sections_le n x φ)).trans (span_sections_le ..))
  filter_upwards [eventually_cofinite_ne OnePoint.infty] with s ne
  rw [valuesAt_map_substitutionMatrix]
  cases s with
  | infty => exact (ne rfl).elim
  | coe s =>
    unfold φ
    rw [affineLine_finite,Sub.valuesAt,Sub.valuesAt,Sub.map_map,row,
      Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr hnz),← Sub.map_map]
    exact Sub.map_mono _ base

variable [Infinite k]

/-- An integral substitution on the common inverse image maps the reduction into
the sections of the reduced pullback. -/
theorem reduced_sections (r : M.Reduction σ N) (a b : ι → K) (nz : ∀ j, b j ≠ 0) (i : ι)
    (he : 0 < e) (u v w : ι → O) (hw : ∀ j, algebraMap O K (w j) ≠ 0)
    (hu : ∀ j, algebraMap O K (u j) = algebraMap O K (w j) * (b i / b j))
    (hv : ∀ j, algebraMap O K (v j) = algebraMap O K (w j) * ((a i - a j) / b j)) (x : Subbundle M) :
    (r.app ((x.sections (Fintype.card ι * e)).comap (inverseColumns e a b))).map
      (columnMatrix e (σ ∘ u) (σ ∘ v) (σ ∘ w)) ≤
      (r.subbundleHom (Subbundle.pullback (affineLine (a i) (b i) (nz i)) x)).sections
        (Fintype.card ι * e) := by
  let L := (x.sections (Fintype.card ι * e)).comap (inverseColumns e a b)
  let y := Subbundle.pullback (affineLine (a i) (b i) (nz i)) x
  have h : (columnMatrix e u v w).mapAlgebraMap K ∈ L.hom (y.sections (Fintype.card ι * e)) := by
    rw [mapAlgebraMap,columnMatrix_map,Sub.mem_hom]
    exact Sub.map_le_iff_forall_onTuples_mem.mp
      (affine_sections a b nz i he _ _ _ hw hu hv x)
  refine le_trans ?_ (r.app_le_sections y _)
  rw [← columnMatrix_map,Sub.map_le_iff_forall_onTuples_mem]
  exact Sub.mem_hom.mp (r.isLax.mem_hom _ h)

end JetGeometry
