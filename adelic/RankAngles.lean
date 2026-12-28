import DirectionRead
import AngleSectors

/-!
# A step of rank one half stores the angle

In any linear apartment with the specified normal laws,
the distance between the steps at zero of two unit
directions is their angle divided by π.
-/

noncomputable section
open MeasureTheory ProbabilityTheory CatZeroCone RealFiltration MetricLattice
  ValuedLattice CompleteMetricLattice Set Filter
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Angles
open FlatLaw
universe u
variable {L : Type u} [CompleteMetricLattice L]
  {U : Type*} [AddCommGroup U] [Module ℝ U]
  (F : U → RealFiltration L)
  (plus : ∀ x y, F (x+y) = F x ∔ F y)
  (times : ∀ (c : ℝ≥0) x, F ((c:ℝ) • x) = c • F x)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice L} {E : L → Set Ω} (h : Law D P E)
  (one : val (⊤ : L) = 1) (inside : ∀ x, (F x).StepsIn D)
local notation "r(" x ")" => FlatLaw.read E (F (x))

omit [AddCommGroup U] [Module ℝ U] in
include h one inside in
theorem crossing (x y : U) :
    P.real {ω | 0 ≤ r(x) ω ∧ r(y) ω < 0} =
      val ((F x).step 0) - val ((F x).step 0 ⊓ (F y).step 0) := by
  have eq : {ω | 0 ≤ r(x) ω ∧ r(y) ω < 0} =ᵐ[P]
      E ((F x).step 0) \ E ((F y).step 0) := by
    filter_upwards [h.level (inside x) one 0,h.level (inside y) one 0] with ω l u
    simp only [Set.mem_sdiff,l,u,not_le]
  rw [measureReal_congr eq]
  have z := measureReal_inter_add_sdiff (μ := P)
    (s := E ((F x).step 0)) (h.1 ((F y).step 0))
  rw [h.2 _ (inside x 0) _ (inside y 0),h.mass (inside x 0)] at z
  linarith only [z]

variable (gaussian : ∀ x t, val ((F x).step t) =
  (gaussianReal 0 ⟨‖F x‖^2,sq_nonneg _⟩).real (Ici t))
open Real
include plus times one gaussian

theorem unit_distance {x y : U} (hx : ‖F x‖ = 1) (hy : ‖F y‖ = 1) :
    dist ((F x).step 0) ((F y).step 0) = arccos ⟪F x,F y⟫ / π := by
  obtain ⟨T,m,R,A,B,law,all⟩ := common_measure F plus times one
  let t := arccos ⟪F x,F y⟫
  have lo := CatZeroCone.inner_le_norm_mul_norm (F x) (F (-y))
  rw [negative F plus times,(isOpposite_map_neg F plus y).norm_eq,hx,hy] at lo
  have hi := CatZeroCone.inner_le_norm_mul_norm (F x) (F y)
  rw [hx,hy] at hi
  have cos_t : cos t = ⟪F x,F y⟫ := Real.cos_arccos (by linarith) (by linarith)
  have agree (a b : ℝ) :
      (R : Measure T).map (fun ω => a * FlatLaw.read B (F x) ω + b * FlatLaw.read B (F y) ω) =
        plane.map (fun z => a*ray 0 z+b*ray t z) := by
    rw [read_pair F plus times law one all gaussian]
    symm
    apply proj_ray
    rw [sub_zero,cos_t]
    exact unit_combination F plus times hx hy a b
  have e := cross_equal (law.measurable _) (law.measurable _) (meas_ray 0) (meas_ray t) agree
  rw [crossing F law one all] at e
  have q : val ((F x).step 0) - val ((F x).step 0 ⊓ (F y).step 0) = t/(2*π) :=
    e.trans (mass_exact t ⟨arccos_nonneg _,arccos_le_pi _⟩)
  have half_step (z : U) (hz : ‖F z‖ = 1) : val ((F z).step 0) = 1/2 := by
    rw [gaussian]
    refine normal_half _ ?_
    intro a
    have bad := congrArg (fun v : ℝ≥0 => (v:ℝ)) a
    change ‖F z‖ ^2 = 0 at bad
    norm_num [hz] at bad
  rw [MetricLattice.dist_eq_val_add_sub,half_step x hx,half_step y hy]
  have two : t/(2*π) = t/π/2 := by ring
  rw [half_step x hx,two] at q
  change _ = t/π
  linarith only [q]

end HeightGeometry.Angles
