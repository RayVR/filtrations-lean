import ContactExtension

/-!
# A bound for the loss of distance at new points

Apply the variational principle of each filtration to the other.
The sum of the two errors bounds the loss of distance over any
finite family of common full contacts. The marked sets can differ.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {ν : I ↪ OnePoint K} {μ : J ↪ OnePoint K} {ρ : L ↪ OnePoint K}
  {z : I → X} {v : L → X} {w : J → ℝ≥0}

local notation "h" => hnFiltration ν z
local notation "k" => hnFiltration ρ v
local notation "addAt" a:max i:max => w i • LimitBundleFiltration.fibre a (μ i)
local notation "term(" a ", " b ", " i ")" =>
  localParabolicDegree (μ i) (addAt a i) b - (w i : ℝ) * ⟪a,b⟫

/-- On disjoint new marks the old variational slack bounds the
total excess over the global pairing, with different scales allowed. -/
theorem sum_contact_excess (off : ∀ i j, ν i ≠ μ j)
    (hit : ∀ j, w j * ‖h‖^2 ≤ localParabolicDegree (μ j) (addAt (h) j) (h))
    {ξ : LimitBundleFiltration X} (finite : ξ.HasFiniteDegree) :
    ∑ j, term(h,ξ,j) ≤ ⟪h,ξ⟫ - parabolicDegree ν z ξ := by
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← NNReal.coe_sum]
  refine full_contact_budget (y := fun j => addAt (h) j) off ?_ ?_ finite
  · rw [NNReal.coe_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [CatZeroCone.norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fibre_le ..) (w j).coe_nonneg
  · rw [NNReal.coe_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hit j

/-- The mixed Lipschitz inequality converts the two local gains
into an estimate for distances. No division is needed at zero. -/
theorem contact_distance_loss (off : ∀ i j, ν i ≠ μ j) (off' : ∀ i j, ρ i ≠ μ j)
    (hit : ∀ j, w j * ‖h‖^2 ≤ localParabolicDegree (μ j) (addAt (h) j) (h))
    (hit' : ∀ j, w j * ‖k‖^2 ≤ localParabolicDegree (μ j) (addAt (k) j) (k)) :
    dist (h) (k) * ∑ j, (w j : ℝ) *
      (dist (h) (k) - dist ((h).fibre (μ j)) ((k).fibre (μ j))) ≤
      (⟪h,k⟫ - parabolicDegree ν z (k)) + (⟪k,h⟫ - parabolicDegree ρ v (h)) := by
  have left := sum_contact_excess (z := z) (w := w) off hit (isGradientOn_hnFiltration ρ v).mem
  have right := sum_contact_excess (z := v) (w := w) off' hit' (isGradientOn_hnFiltration ν z).mem
  refine le_trans ?_ (add_le_add left right)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have bound := localParabolicDegree_sub_sub_le (μ j) (addAt (h) j) (addAt (k) j) (h) (k)
  rw [dist_smul_smul] at bound
  rw [CatZeroCone.inner_comm (k) (h)]
  have sq := congrArg (fun x : ℝ => (w j : ℝ) * x) (dist_sq_eq (h) (k))
  linarith only [bound,hit j,hit' j,sq]

end JetGeometry
