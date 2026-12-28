import WindowPrice
import WindowLimit
import WindowIntegral

/-!
# Every secant lies between the two image ranks

Choose the scale that takes this interval to one
unit of depth. The step rays are scale invariant.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {P : PlaceModule O} (A : Matrix R I O)
variable (J : GaussianLogVolume O) (p : I → Label)
local notation "B" => J.placeModule.ball
local notation "D" => domain J.toConvexLogVolume p

def profile (J : GaussianLogVolume O) (A : Matrix R I O) (p : I → Label) (t : ℝ) :=
  cutRank J A ((-t) +ᵥ p)

omit [Fintype I] in
theorem shift_scale (a b : ℝ) (c : ℝ≥0) (hc : (c:ℝ)*(b-a) = 1) :
    (1:ℝ) +ᵥ (c • ((-b) +ᵥ p)) = c • ((-a) +ᵥ p) := by
  funext i
  change (1:ℝ) +ᵥ (c • ((-b) +ᵥ p i)) = c • ((-a) +ᵥ p i)
  apply Prod.ext
  · rfl
  change (c:ℝ)*((p i).2 + -b)+1 = (c:ℝ)*((p i).2 + -a)
  linarith only [hc]

variable [DecidableEq R]

theorem secants : Bounds (excess J A p) (profile J A p) := by
  intro a b lt
  let c : ℝ≥0 := ⟨(b-a)⁻¹, (inv_pos.mpr (sub_pos.mpr lt)).le⟩
  have pos : 0 < c := inv_pos.mpr (sub_pos.mpr lt)
  have eq : (c:ℝ)*(b-a) = 1 := inv_mul_cancel₀ (sub_pos.mpr lt).ne'
  have w := unit_bounds A J (c • ((-b) +ᵥ p))
  rw [change_price,shift_scale p a b c eq,rank_smul A J _ pos,rank_smul A J _ pos,
    price_homogeneous A J _ pos,price_homogeneous A J _ pos,← mul_sub] at w
  change profile J A p b ≤ (c:ℝ)*(excess J A p a-excess J A p b) ∧
    (c:ℝ)*(excess J A p a-excess J A p b) ≤ profile J A p a at w
  have u := mul_le_mul_of_nonneg_left w.1 (sub_pos.mpr lt).le
  have v := mul_le_mul_of_nonneg_left w.2 (sub_pos.mpr lt).le
  rw [← mul_assoc,mul_comm (b-a),eq,one_mul] at v
  rw [← mul_assoc (b-a) (c:ℝ),mul_comm (b-a) (c:ℝ),eq,one_mul] at u
  exact ⟨u,v⟩

theorem coarea_interval {a b : ℝ} (le : a ≤ b) :
    (∫ t in a..b, profile J A p t) = excess J A p a - excess J A p b :=
  (secants A J p).integral le

end HeightGeometry.Windows
