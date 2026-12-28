import Height

/-!
# The cost of removal under a conditional projection

The projection of a sum can differ from the sum of
the projections. The increase in the inner product
under projection bounds the square of this error.
A free scalar gives a family of bounds on the height.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry EntropyCone Function LatticeBox DigitProfile
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)

variable {α : Type} {G : SampleSpace → α} {x y : X}

theorem conditional_sum_error (hy : DependsOnVar y G) (x : X) :
    dist (condProj G (y ∔ x)) (y ∔ condProj G x) ^ 2 ≤
      2 * (⟪y,condProj G x⟫ - ⟪y,x⟫) := by
  have short := dist_condProj_condProj_le G (y ∔ x) x
  rw [dist_coneAdd_self] at short
  have gain := hy.inner_le_inner_condProj (y ∔ x)
  rw [CatZeroCone.inner_comm _ y,inner_self_coneAdd,CatZeroCone.inner_comm _ y] at gain
  rw [coneAdd_comm y (condProj G x)]
  exact (dist_coneAdd_sq_le ..).trans (by
    linarith only [pow_le_pow_left₀ dist_nonneg short 2,gain])

theorem conditional_displacement (x y : X) (G : SampleSpace → α) :
    ‖condProj G x‖ ≤ dist (condProj G (y ∔ x)) y := by
  let p := condProj G x
  have gain := (dependsOnVar_condProj G x).inner_le_inner_condProj (y ∔ x)
  have lower := inner_add_inner_le p y x
  rw [CatZeroCone.inner_comm p x,inner_condProj_self,
    CatZeroCone.inner_comm p (y ∔ x)] at lower
  have lip := inner_sub_inner_le p (condProj G (y ∔ x)) y
  rw [CatZeroCone.inner_comm p (condProj G (y ∔ x))] at lip
  rcases (CatZeroCone.norm_nonneg p).eq_or_lt with eq | pos
  · exact eq.ge.trans dist_nonneg
  apply le_of_mul_le_mul_left _ pos
  unfold p at *
  linarith only [lower,gain,lip]

theorem conditional_height_bound (hy : DependsOnVar y G) (x : X) (q Λ : ℝ≥0)
    {T : X → ℝ} [IsLocalSum Λ T]
    (inv : ∀ g : LocalPerm, g • G = G → ∀ u, T (g • u) = T u) :
    lipschitzHeight Λ y T ≤ (q:ℝ) * lipschitzHeight Λ (y ∔ x) T +
      (Λ:ℝ) * (dist y (q • (y ∔ condProj G x)) +
        (q:ℝ) * Real.sqrt (2 * (⟪y,condProj G x⟫ - ⟪y,x⟫))) := by
  let w := condProj G (y ∔ x)
  have le := lipschitzHeight_le_add_dist (Λ := Λ) (x := y) (y := q • w) (T := T)
  rw [lipschitzHeight_smul] at le
  refine le.trans (add_le_add (mul_le_mul_of_nonneg_left
    (lipschitzHeight_condProj_le _ inv) q.coe_nonneg) (mul_le_mul_of_nonneg_left ?_ Λ.coe_nonneg))
  refine (dist_triangle y (q • (y ∔ condProj G x)) (q • w)).trans (add_le_add le_rfl ?_)
  rw [dist_smul_smul,dist_comm]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (conditional_sum_error hy x)) q.coe_nonneg

theorem acute_removal_bound (hy : DependsOnVar y G) (acute : 0 ≤ ⟪y,x⟫) (Λ : ℝ≥0) :
    lipschitzHeight Λ y ≤ lipschitzHeight Λ (y ∔ x) +
      (Λ:ℝ) * (‖condProj G x‖ + Real.sqrt (2 * ‖y‖ * ‖condProj G x‖)) := by
  have bound := conditional_height_bound hy x 1 Λ (T := 0) (fun _ _ _ => rfl)
  rw [one_smul,dist_self_coneAdd,NNReal.coe_one,one_mul,one_mul] at bound
  refine bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.sqrt_le_sqrt ?_)) Λ.coe_nonneg))
  linarith only [acute,inner_le_norm_mul_norm y (condProj G x)]

end JetGeometry
