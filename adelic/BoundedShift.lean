import BoundedLattice

/-!
# The part of the pairing invariant under bounded changes

Projection is self-adjoint for the cone pairing. If two flags
lie between finite translates of one another, the difference of
their pairings with any probe equals the difference with its
projection. In particular projection preserves their distance.
-/

noncomputable section
open RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology IsSortingLattice
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "V" => Ultrapower (RealFiltration L)
local notation "C(" a ")" => ofConst (hyperfilter ℕ) (RealFiltration.const (L := L) a)

theorem probe_ext {X : Type*} [CatZeroCone X] {x y : X}
    (eq : ∀ z, ⟪z,x⟫ = ⟪z,y⟫) : x = y := by
  exact ext_inner_right fun z => by rw [CatZeroCone.inner_comm,eq z,CatZeroCone.inner_comm]

theorem boundedPart_adjoint (z x : V) :
    ⟪z,boundedPart x⟫ = ⟪boundedPart z,x⟫ := by
  rw [CatZeroCone.inner_comm,boundedPart_pairing z _ (boundedPart_fixed x),
    CatZeroCone.inner_comm,← boundedPart_pairing x _ (boundedPart_fixed z)]

theorem boundedPart_zero : boundedPart (0 : V) = 0 := by
  exact probe_ext fun z => by rw [boundedPart_adjoint,CatZeroCone.inner_zero_right,CatZeroCone.inner_zero_right]

theorem boundedPart_smul (a : ℝ≥0) (x : V) :
    boundedPart (a • x) = a • boundedPart x := by
  exact probe_ext fun z => by
    rw [boundedPart_adjoint,CatZeroCone.inner_smul_right,CatZeroCone.inner_smul_right,boundedPart_adjoint]

theorem boundedPart_shift (x : V) (c : ℝ) :
    boundedPart (x.shift c) = (boundedPart x).shift c := by
  exact probe_ext fun z => by
    rw [boundedPart_adjoint,Ultralimit.inner_shift,Ultralimit.inner_shift,
      mean_boundedPart,boundedPart_adjoint]

theorem shift_between {x y : V} {a b : ℝ} (low : x.shift a ≤ y) (high : y ≤ x.shift b)
    {u v : V} (le : u ≤ v) (eq : u.mean = v.mean) :
    ⟪y,v⟫ - ⟪y,u⟫ = ⟪x,v⟫ - ⟪x,u⟫ := by
  have shift (c : ℝ) :
      ⟪x.shift c,v⟫ - ⟪x.shift c,u⟫ = ⟪x,v⟫ - ⟪x,u⟫ := by
    rw [CatZeroCone.inner_comm _ v,CatZeroCone.inner_comm _ u,
      Ultralimit.inner_shift,Ultralimit.inner_shift,eq,add_sub_add_right_eq_sub,
      CatZeroCone.inner_comm,CatZeroCone.inner_comm u]
  exact ((monotone_inner_sub le high).trans_eq (shift b)).antisymm
    ((shift a).symm.trans_le (monotone_inner_sub le low))

/-- A finite change in jump locations has the same effect on
a pairing as it has on the projected pairing. -/
theorem bounded_change {x y : V} {a b : ℝ} (low : x.shift a ≤ y) (high : y ≤ x.shift b)
    (z : V) :
    ⟪z,y⟫ - ⟪z,boundedPart y⟫ = ⟪z,x⟫ - ⟪z,boundedPart x⟫ := by
  let u := z ⊓ boundedPart z
  have m : u.mean = (boundedPart z).mean := by
    rw [← mean_boundedPart u]
    simp only [u,boundedPart_inf,boundedPart_fixed,inf_idem]
  have a := shift_between low high (show u ≤ z from inf_le_left) (m.trans (mean_boundedPart z))
  have b := shift_between low high (show u ≤ boundedPart z from inf_le_right) m
  rw [boundedPart_adjoint,boundedPart_adjoint,CatZeroCone.inner_comm z y,
    CatZeroCone.inner_comm z x,CatZeroCone.inner_comm _ y,CatZeroCone.inner_comm _ x]
  linarith only [a,b]

theorem projection_distance {x y : V} (h : ∀ z : V,
    ⟪z,y⟫ - ⟪z,boundedPart y⟫ = ⟪z,x⟫ - ⟪z,boundedPart x⟫) :
    dist x y = dist (boundedPart x) (boundedPart y) := by
  have a := h x
  have b := h y
  have pair (z w : V) : ⟪z,boundedPart w⟫ = ⟪boundedPart z,boundedPart w⟫ := by
    rw [boundedPart_adjoint,boundedPart_adjoint (boundedPart z),boundedPart_fixed]
  rw [pair x,pair x x,inner_self,inner_self] at a
  rw [pair y,pair y x,inner_self,inner_self,CatZeroCone.inner_comm y,
    CatZeroCone.inner_comm (boundedPart y)] at b
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_eq,dist_sq_eq]
  linarith only [a,b]

end JetGeometry
