import RotationLaw

/-!
# Intersections of two nearby rotated steps

Two steps at the same positive level have a large intersection
when the angle is small. The sum puts that intersection at a
strictly higher level after normalization.
-/

noncomputable section
open RealFiltration CatZeroCone CatZeroCone.Ultralimit MetricLattice
  Filter Topology Discrete Discrete.PartitionProfile ValuedModule
open scoped NNReal RealInnerProductSpace
open CompleteMetricLattice

namespace JetGeometry
variable {K : Type} [Field K] (G : GaussianModel K) (u : PartitionProfile)
local notation "f" => G.filtration u
local notation "X" => Symmetry.copy 0 • (G.filtration u)
local notation "Y" => Symmetry.copy 1 • (G.filtration u)

private theorem strict_angle {r w t : ℝ≥0} (pos : 0 < t)
    (hr : (r:ℝ)^2 = (1:ℝ)^2 + (t:ℝ)^2)
    (hw : (w:ℝ)^2 = (2:ℝ)^2 + (t:ℝ)^2) :
    1 < (r:ℝ) ∧ 0 < (w:ℝ) ∧ (w:ℝ) < r+1 := by
  have high : 1 < (r:ℝ) := by
    nlinarith only [hr,sq_pos_of_pos (NNReal.coe_pos.mpr pos),r.coe_nonneg]
  refine ⟨high,?_,?_⟩
  · nlinarith only [hw,sq_nonneg (t:ℝ),w.coe_nonneg]
  nlinarith only [high,hw,hr,w.coe_nonneg]

private theorem double (x y : G.M.Filtration) (t : ℝ≥0) :
    (x ∔ t • y) ∔ x = (2:ℝ≥0) • x ∔ t • y := by
  rw [coneAdd_comm x,coneAdd_comm ((2:ℝ≥0) • x)]
  simpa only [one_smul,one_add_one_eq_two] using
    coneAdd_smul_coneAdd_smul (t • y) x 1 1

theorem angle_bound {a b R : ℝ} (ha : 0 < a) (hb : b < a) (hR : 0 < R) :
    ∃ c : ℝ, a < c ∧ 2 * val ((f).step a) ≤
      val ((f).step b) + val ((f).step R) + val ((f).step c) := by
  let t : ℝ≥0 := ⟨(a-b)/R,div_nonneg (sub_nonneg.mpr hb.le) hR.le⟩
  have pt : 0 < t := NNReal.coe_pos.mp (div_pos (sub_pos.mpr hb) hR)
  have prod : (t:ℝ) * R = a-b := div_mul_cancel₀ _ hR.ne'
  obtain ⟨r,hr,g,eg⟩ := rotation_radius G u 1 t
  obtain ⟨w,hw,k,ek⟩ := rotation_radius G u 2 t
  rw [NNReal.coe_one] at hr
  rw [NNReal.coe_two] at hw
  obtain ⟨high,pw,lt⟩ := strict_angle pt hr hw
  have pr : (0:ℝ) < r := zero_lt_one.trans high
  rw [one_smul] at eg
  let z := (X) ∔ t • (Y)
  let c := ((r:ℝ)*a+a)/w
  refine ⟨c,(lt_div_iff₀' pw).mpr ?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_right lt ha]
  have mass : val (z.step (r*a)) = val ((f).step a) := by
    rw [show z = _ from eg,symmetry_rank,step_smul (NNReal.coe_pos.mp pr).ne',
      mul_div_cancel_left₀ _ pr.ne']
  have overlap : val (z.step (r*a) ⊓ (X).step a) ≤ val ((f).step c) := by
    refine (val_mono (step_inf_step_le_step_coneAdd z (X) _ _)).trans_eq ?_
    dsimp only [z]
    rw [double,ek,symmetry_rank,step_smul (NNReal.coe_pos.mp pw).ne']
  have join : z.step (r*a) ⊔ (X).step a ≤ (X).step b ⊔ (Y).step R := by
    refine sup_le ?_ (((X).antitone_step hb.le).trans le_sup_left)
    have le : b + t*R ≤ r*a := by linarith only [prod,mul_lt_mul_of_pos_right high ha]
    refine (z.antitone_step le).trans ?_
    have h := step_coneAdd_le_sup (X) (t • (Y)) b (t*R)
    rwa [step_smul pt.ne',mul_div_cancel_left₀ _ (NNReal.coe_pos.mpr pt).ne'] at h
  have low := (val_mono join).trans (val_sup_le ..)
  have eq := val_sup_add_val_inf (z.step (r*a)) ((X).step a)
  rw [mass,symmetry_rank] at eq
  rw [symmetry_rank,symmetry_rank] at low
  linarith only [low,overlap,eq]

end JetGeometry
