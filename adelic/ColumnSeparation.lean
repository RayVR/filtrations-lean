import ColumnRules

/-!
# Separating one column from a span

Use a row that vanishes on all columns outside a
specified set. If the row does not vanish on i, the
preimage in direction i lies in the join for this set.
-/

noncomputable section
open Set Matrix ValuedModule MetricLattice ValuedLattice
namespace HeightGeometry.Columns
variable {K R I : Type} [Field K] [Fintype R] {M : ValuedModule K}
  {v : I → Matrix R Unit K} {U : I → M.Sub Unit} {B : M.Sub R}
  {A C : M.Sub Unit} {i : I}

theorem row_form (f : Matrix R Unit K →ₗ[K] K) :
    ∃ w : Matrix Unit R K, ∀ a : Matrix R Unit K, w * a = f a • 1 := by
  classical
  let e (r : R) : Matrix R Unit K := Matrix.of fun s _ => if r = s then 1 else 0
  refine ⟨Matrix.of fun _ r => f (e r),?_⟩
  intro a
  have eq : ∑ r, a r () • e r = a := by
    ext s j
    simp [Matrix.sum_apply,e]
  have decomp := congrArg f eq
  simp only [map_sum,map_smul,smul_eq_mul] at decomp
  ext x y
  cases x
  cases y
  rw [← decomp,Matrix.mul_apply]
  simp [mul_comm]

theorem restrict_by {w : Matrix Unit R K} (gen : Generates v U B)
    (h : ∀ j, w * v j ∈ (U j).hom C) : w ∈ B.hom C :=
  (Sub.le_infComap_iff.mp ((gen _).mpr (fun j => M.mem_infComap.mpr ⟨gen.member j,h j⟩))).2

theorem force {w : Matrix Unit R K} {p : Matrix R Unit K} (h : w ∈ B.hom C)
    {c : K} (ne : c ≠ 0) (eq : w * p = c • 1) :
    A.infComap p B ≤ C := by
  apply Sub.one_mem_hom_iff_le.mp
  apply (Submodule.smul_mem_iff_of_isUnit _ (isUnit_iff_ne_zero.mpr ne)).mp
  rw [← eq,Sub.mem_hom]
  intro x hx
  rw [Matrix.onTuples_mul]
  exact Sub.mem_hom.mp h _ (Sub.mem_infComap.mp hx).2

theorem price_upper (gen : Generates v U B) {s : Set I}
    (out : v i ∉ Submodule.span K (v '' s)) (le : ∀ j ∉ s, U j ≤ C) :
    A.infComap (v i) B ≤ C := by
  obtain ⟨f,ne,zero⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨w,e⟩ := row_form f
  apply force _ ne (e (v i))
  apply restrict_by gen
  intro j
  rw [e]
  by_cases hj : j ∈ s
  · have z : f (v j) = 0 := zero (Submodule.subset_span ⟨j,hj,rfl⟩)
    rw [z,zero_smul]
    exact zero_mem _
  exact Submodule.smul_mem _ _ (Sub.one_mem_hom_iff_le.mpr (le j hj))

theorem price_lower (gen : Generates v U B) {s : Set I}
    (mem : v i ∈ Submodule.span K (v '' s)) (le : ∀ j ∈ s, C ≤ U j) :
    C ⊓ A ≤ A.infComap (v i) B := by
  rw [Sub.le_infComap_iff]
  refine ⟨inf_le_right,Submodule.span_le.mpr ?_ mem⟩
  rintro _ ⟨j,hj,rfl⟩
  exact Sub.hom_mono (inf_le_left.trans (le j hj)) le_rfl (gen.member j)

end HeightGeometry.Columns
