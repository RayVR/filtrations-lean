import SingularPart

/-!
# Orthogonal product decomposition of the ultrapower

The two projections split every pairing and every squared distance.
Every pair of elements from their respective images occurs. The
inverse takes the cone sum, which is twice the metric midpoint.
-/

noncomputable section
open RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology IsSortingLattice
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "V" => Ultrapower (RealFiltration L)
local notation "C(" a ")" => ofConst (hyperfilter ℕ) (RealFiltration.const (L := L) a)

theorem singularPart_adjoint (z x : V) :
    ⟪z,singularPart x⟫ = ⟪singularPart z,x⟫ := by
  rw [singularPart_pairing,CatZeroCone.inner_comm (singularPart z),
    singularPart_pairing,CatZeroCone.inner_comm x z,boundedPart_adjoint,CatZeroCone.inner_comm x]

theorem singularPart_smul (a : ℝ≥0) (x : V) :
    singularPart (a • x) = a • singularPart x :=
  probe_ext fun z => by
    rw [singularPart_adjoint,CatZeroCone.inner_smul_right,CatZeroCone.inner_smul_right,
      singularPart_adjoint]

theorem singularPart_eq_self {x : V} (h : boundedPart x = 0) : singularPart x = x :=
  probe_ext fun z => by rw [singularPart_pairing,h,CatZeroCone.inner_zero_right,sub_zero]

theorem singularPart_boundedPart (x : V) : singularPart (boundedPart x) = 0 :=
  probe_ext fun z => by
    rw [singularPart_pairing,boundedPart_fixed,sub_self,CatZeroCone.inner_zero_right]

theorem singularPart_fixed (x : V) : singularPart (singularPart x) = singularPart x :=
  singularPart_eq_self (boundedPart_singularPart x)

theorem parts_pair (x y : V) :
    ⟪x,y⟫ = ⟪boundedPart x,boundedPart y⟫ + ⟪singularPart x,singularPart y⟫ := by
  rw [← boundedPart_adjoint,boundedPart_fixed,← singularPart_adjoint,singularPart_fixed,
    singularPart_pairing]
  ring

theorem parts_norm (x : V) : ‖x‖^2 = ‖boundedPart x‖^2 + ‖singularPart x‖^2 := by
  simpa only [inner_self] using parts_pair x x

theorem parts_distance (x y : V) :
    dist x y ^ 2 = dist (boundedPart x) (boundedPart y) ^ 2 +
      dist (singularPart x) (singularPart y) ^ 2 := by
  rw [dist_sq_eq,dist_sq_eq,dist_sq_eq,parts_pair x y,parts_norm x,parts_norm y]
  ring

theorem singularPart_short (x y : V) : dist (singularPart x) (singularPart y) ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by
    rw [parts_distance x y]
    exact le_add_of_nonneg_left (sq_nonneg _))

@[fun_prop] theorem continuous_singularPart :
    Continuous (singularPart (L := L)) := (LipschitzWith.mk_one singularPart_short).continuous

theorem parts_sum (x : V) : x = boundedPart x ∔ singularPart x := by
  have h (z : V) : ⟪z,x⟫ = ⟪z,boundedPart x⟫ + ⟪z,singularPart x⟫ := by
    rw [singularPart_pairing]
    ring
  exact eq_coneAdd_of_inner_eq_add (h _) (h _) (h _)

/-- Every pair of coordinates has a preimage. -/
theorem parts_onto {x y : V} (reg : boundedPart x = x) (pure : boundedPart y = 0) :
    boundedPart (x ∔ y) = x ∧ singularPart (x ∔ y) = y := by
  have orth : ⟪x,y⟫ = 0 := by
    rw [boundedPart_pairing y x reg,pure,CatZeroCone.inner_zero_right]
  have a : ⟪x,boundedPart (x ∔ y)⟫ = ‖x‖^2 := by
    rw [boundedPart_adjoint,reg,inner_self_coneAdd,orth,add_zero]
  have b : ⟪y,singularPart (x ∔ y)⟫ = ‖y‖^2 := by
    rw [singularPart_adjoint,singularPart_eq_self pure,coneAdd_comm,inner_self_coneAdd,
      CatZeroCone.inner_comm y x,orth,add_zero]
  have e := parts_norm (x ∔ y)
  rw [norm_coneAdd_sq,orth] at e
  have h : dist x (boundedPart (x ∔ y))^2 + dist y (singularPart (x ∔ y))^2 = 0 := by
    rw [dist_sq_eq,dist_sq_eq,a,b]
    linarith only [e]
  obtain ⟨u,v⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  exact ⟨(dist_eq_zero.mp (sq_eq_zero_iff.mp u)).symm,(dist_eq_zero.mp (sq_eq_zero_iff.mp v)).symm⟩

end JetGeometry
