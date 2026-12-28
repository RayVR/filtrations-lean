import CoordinateChange

/-!
# Reduction commutes with an invertible coordinate change

The reduced sections, after the common substitution, lie in
both candidate subbundles. Their dimension per coefficient tends
to the common rank. The two subbundles therefore coincide.
-/
noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone Matrix
open scoped MatrixGroups NNReal RealInnerProductSpace
namespace JetGeometry

variable {K : Type} [Field K] {M : RankModule K}
variable [Infinite K] {O k : Type} [CommRing O] [Algebra O K] [Field k] [Infinite k]
  {N : RankModule k} {σ : O →+* k} (r : M.Reduction σ N)
  (T : Matrix (Fin 2) (Fin 2) O) (G : GL (Fin 2) K) (H : GL (Fin 2) k)
  (up : T.map (algebraMap O K) = G.val) (down : T.map σ = H.val)
include up down

/-- An integral coordinate change with invertible reduction passes through
reduction of finite-degree subbundles. -/
theorem integral_transport {x : Subbundle M} (hx : x ∈ finiteDegree M) :
    r.subbundleHom (Subbundle.pullback (RationalMap.mobius G) x) =
      Subbundle.pullback (RationalMap.mobius H) (r.subbundleHom x) := by
  let y := r.subbundleHom (Subbundle.pullback (RationalMap.mobius G) x)
  let z := Subbundle.pullback (RationalMap.mobius H) (r.subbundleHom x)
  have lower : val x ≤ val (y ⊓ z) := by
    refine le_of_forall_nat_mul_le_add (c := x.quotientDegree) fun e => ?_
    let L := (r.app (x.sections e)).map (substMatrix H.val e)
    have common : span L ≤ y ⊓ z := by
      refine le_inf ((gc_span_sections e _ _).mpr ?_) ((gc_span_sections e _ _).mpr ?_)
      · have integral : (substMatrix T e).mapAlgebraMap K ∈
            (x.sections e).hom ((Subbundle.pullback (RationalMap.mobius G) x).sections e) := by
          rw [mapAlgebraMap,substMatrix_map,up,Sub.mem_hom]
          exact Sub.map_le_iff_forall_onTuples_mem.mp (sections_subst G x e)
        have step := r.isLax.mem_hom (substMatrix T e) integral
        rw [substMatrix_map,down] at step
        exact (Sub.map_le_iff_forall_onTuples_mem.mpr (Sub.mem_hom.mp step)).trans
          (r.app_le_sections _ _)
      exact (Sub.map_mono _ (r.app_le_sections x e)).trans (sections_subst H _ _)
    have eq : dim L = dim (x.sections e) := (dim_subst H _).trans (r.dim_app _)
    calc
      _ = dim L + x.sectionDeficit e := by rw [eq,sectionDeficit,add_sub_cancel]
      _ ≤ _ := add_le_add (dim_le_mul_val_span.trans
        (mul_le_mul_of_nonneg_left (val_mono common) (Nat.cast_nonneg e))) (le_ciSup hx e)
  have ey : val y = val x := by simp only [y,MetricLatticeHom.val_map]
  have ez : val z = val x := by simp only [z,MetricLatticeHom.val_map]
  exact (eq_of_le_of_val_le inf_le_left (ey.trans_le lower)).symm.trans
    (eq_of_le_of_val_le inf_le_right (ez.trans_le lower))

/-- The same identity holds for each step of a finite filtration. -/
theorem filtration_transport {ξ : BundleFiltration M} (h : ξ.HasFiniteDegreeSteps) :
    (ξ.map (Subbundle.pullback (RationalMap.mobius G))).map r.subbundleHom =
      (ξ.map r.subbundleHom).map (Subbundle.pullback (RationalMap.mobius H)) := by
  ext a : 1
  exact integral_transport r T G H up down (h.stepsIn a)

end JetGeometry
