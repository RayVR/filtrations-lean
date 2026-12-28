import JoinPrices

/-!
# Test all directions

The unit sphere suffices by separation of convex sets.
Opposite coordinate directions supply the uniform bound.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology MeasureTheory

namespace HeightGeometry.Joins
variable {I J X : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype X]
  {L : Type*} [Lattice L] [MetricLattice L]

local notation "Vec" => (X → ℝ)
local notation "Dir" => (Subtype (· ∈ Metric.sphere (0 : X → ℝ) 1))

/-- Evaluate labels on the unit sphere of the coordinate space. -/
def evaluate (X : Type) [Fintype X] :
    (X → ℝ) →ₗ[ℝ] C(↥(Metric.sphere (0 : X → ℝ) 1),ℝ) where
  toFun v := ⟨fun z => v ⬝ᵥ z.val,continuous_const.dotProduct continuous_subtype_val⟩
  map_add' _ _ := ContinuousMap.ext fun _ => add_dotProduct _ _ _
  map_smul' _ _ := ContinuousMap.ext fun _ => smul_dotProduct _ _ _

theorem eval_eq (v : Vec) (z : Dir) : evaluate X v z = v ⬝ᵥ z.val := rfl

theorem dual_coordinates [DecidableEq X] (φ : Vec →L[ℝ] ℝ) (v : Vec) :
    φ v = v ⬝ᵥ (fun i => φ (Pi.single i 1)) := by
  have decomp : v = ∑ i, v i • Pi.single i (1:ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [decomp,map_sum]
  simp only [map_smul,smul_eq_mul,dotProduct]

theorem test_linear (φ : Vec →L[ℝ] ℝ) (A : I → Vec) (x : Vec)
    (le : evaluate X x ≤ roof (evaluate X) A) : φ x ≤ supAll (φ ∘ A) := by
  classical
  let v := fun i => φ (Pi.single i 1)
  have ev (y : Vec) : φ y = y ⬝ᵥ v := dual_coordinates φ y
  by_cases h : v = 0
  · simp [Function.comp_def,ev,h,supAll_const]
  have pos := norm_pos_iff.mpr h
  let z : Dir := ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne'])⟩
  have e (y : Vec) : evaluate X y z = ‖v‖⁻¹ * φ y := (dotProduct_smul _ _ _).trans (by rw [ev]; rfl)
  have ord : evaluate X x z ≤ roof (evaluate X) A z := le z
  rw [roof_apply] at ord
  simp_rw [e] at ord
  rw [supAll_mul _ (inv_nonneg.mpr pos.le)] at ord
  exact le_of_mul_le_mul_left ord (inv_pos.mpr pos)

variable {u : (X → ℝ) → L} {p : (X → ℝ) →ₗ[ℝ] ℝ} (h : ConvexJoins u p)
include h

theorem sphere_detects : Detects (evaluate X) u := by
  intro S K fs ns fk nk A B le
  refine upper fun i => h.inside_hull B ?_
  by_contra outside
  have cp := (finite_range B).isCompact_convexHull ℝ
  obtain ⟨φ,t,lt,gt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (range B))
    cp.isClosed outside
  have b := test_linear φ B (A i) ((member (evaluate X ∘ A) i).trans le)
  obtain ⟨j,e⟩ := attains (φ ∘ B)
  rw [e] at b
  exact (not_le.mpr ((lt (B j) (subset_convexHull ℝ _ (mem_range_self j))).trans gt)) b

theorem sphere_measure (A : I → Vec) :
    ∃ μ : Measure Dir, IsFiniteMeasure μ ∧
      (∫ z, supAll (fun i => A i ⬝ᵥ z.val) ∂μ) = val (supAll (u ∘ A)) ∧
      ∀ x, (∫ z, max 0 (x ⬝ᵥ z.val) ∂μ) = val (u 0 ⊔ u x) := by
  classical
  let e (i : X) : Vec := Pi.single i (1:ℝ)
  let q := evaluate X
  let w := fun i => hinge q (e i)+hinge q (-e i)
  let b := fun i => val (u 0 ⊔ u (e i))+val (u 0 ⊔ u (-e i))
  have each (i : X) : Increment q u (w i) (b i) :=
    (Increment.segment h _).add (Increment.segment h _)
  have cover : 1 ≤ ∑ i, w i := by
    intro z
    change 1 ≤ (∑ i, w i) z
    rw [ContinuousMap.sum_apply]
    have eq (i : X) : w i z = ‖z.val i‖ := by
      simp only [w,e,q,ContinuousMap.add_apply,hinge_apply,map_neg,ContinuousMap.neg_apply,
        eval_eq,single_dotProduct,one_mul,Real.norm_eq_abs]
      simp only [max_def,abs_eq_max_neg]
      split_ifs <;> linarith
    simp_rw [eq]
    apply (mem_sphere_zero_iff_norm.mp z.property).ge.trans
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i =>
      Finset.single_le_sum (f := fun j => ‖z.val j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  let _ : CompactSpace Dir := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨μ,fin,s,t⟩ := represents h (sphere_detects h) A (Increment.sum Finset.univ each) cover
  simp_rw [roof_apply,eval_eq] at s
  exact ⟨μ,fin,s,t⟩

end HeightGeometry.Joins
