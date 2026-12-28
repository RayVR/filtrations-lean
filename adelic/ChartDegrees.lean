import SectionSplit
import ScaledSections

/-!
# A sum bound for the degrees of two reductions

The two charts differ by multiplication of the coordinate by
a nonzero element whose residue is zero. Take the limit of the
section deficits, then integrate over the steps of a filtration.
-/
noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {O K k : Type} [CommRing O] [Field K] [Algebra O K] [Field k]
  [Infinite K] [Infinite k] {M : RankModule K} {N : RankModule k} {σ : O →+* k}
  (r : M.Reduction σ N) {c : O}

local notation "Pull" nz:max => Subbundle.pullback (scaleLine (algebraMap O K c) nz)

/-- Each coefficient range can pay for the corresponding chart
without a loss at the boundary between the ranges. -/
theorem chart_deficits (nz : algebraMap O K c ≠ 0) (vanish : σ c = 0)
    (x : Subbundle M) (e : ℕ) :
    (r.subbundleHom x).sectionDeficit e + (r.subbundleHom ((Pull nz) x)).sectionDeficit e ≤
      x.sectionDeficit (e + e) := by
  have dims := split_sections r nz vanish (x.sections (e+e)) (r.app_le_sections ..)
    ((r.isLax.monotone (scale_sections nz x (e+e))).trans (r.app_le_sections ..))
  simp only [sectionDeficit,MetricLatticeHom.val_map,Nat.cast_add]
  linarith

/-- The degrees of the reductions of a subbundle in the two
charts sum to at most the original degree. -/
theorem chart_degrees (nz : algebraMap O K c ≠ 0) (vanish : σ c = 0)
    {x : Subbundle M} (hx : x ∈ Subbundle.finiteDegree M) :
    (r.subbundleHom x).quotientDegree + (r.subbundleHom ((Pull nz) x)).quotientDegree ≤
      x.quotientDegree := by
  have left := Subbundle.tendsto_sectionDeficit (r.subbundleHom_mem hx)
  have right := Subbundle.tendsto_sectionDeficit
    (r.subbundleHom_mem (Subbundle.pullback_mem_finiteDegree (scaleLine _ nz) hx))
  exact le_of_tendsto' (left.add right) fun e =>
    (chart_deficits r nz vanish x e).trans (le_ciSup hx (e+e))

/-- The sum bound survives integration over the filtration. -/
theorem filtered_degrees (nz : algebraMap O K c ≠ 0) (vanish : σ c = 0)
    {ξ : BundleFiltration M} (h : ξ.HasFiniteDegreeSteps) :
    BundleFiltration.quotientDegree (ξ.map r.subbundleHom) +
      BundleFiltration.quotientDegree ((ξ.map (Pull nz)).map r.subbundleHom) ≤ ξ.quotientDegree := by
  simp only [BundleFiltration.quotientDegree,lovasz_map]
  rw [← h.isFinite.lovasz_add]
  apply h.isFinite.lovasz_mono
  · change (r.subbundleHom ⊥).quotientDegree +
      (r.subbundleHom ((Pull nz) ⊥)).quotientDegree = Subbundle.quotientDegree ⊥
    rw [(Pull nz).map_bot',r.subbundleHom.map_bot']
    simp
  · change (r.subbundleHom ⊤).quotientDegree +
      (r.subbundleHom ((Pull nz) ⊤)).quotientDegree = Subbundle.quotientDegree ⊤
    rw [(Pull nz).map_top',r.subbundleHom.map_top']
    simp
  exact fun a => chart_degrees r nz vanish (h.stepsIn a)

end JetGeometry
