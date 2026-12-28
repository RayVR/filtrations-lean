import MarkedLattice

/-!
# The subgroup order from distances alone

For marks x, y with reference o, write k(x,y) for the
cosine of π times their distance. Inclusion is equivalent
to k(o,y) k(x,y) = k(o,x). The order refers to the
subgroups that index the marks. The subspaces that
represent them all have the same rank.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter Module
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Marks
open Observations
variable {Λ K : Type} [AddCommGroup Λ] [Field K]
  {ι : Type} [Fintype ι] [Nonempty ι] (b : Basis ι ℤ Λ)
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)
variable {p : AddSubgroup (Λ × Λ) → PartitionProfile} (hp : Compatible p)

def precedes {X : Type*} [Dist X] (o x y : X) : Prop :=
  Real.cos (Real.pi * dist o y) * Real.cos (Real.pi * dist x y) =
    Real.cos (Real.pi * dist o x)

private theorem cancel {a x y h u v w : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (ox : a^2 = a*x*u) (oy : a^2 = a*y*v) (xy : h = x*y*w) :
    v*w = u ↔ h = y^2 := by
  have eu : u = a / x := (eq_div_iff hx.ne').mpr
    (mul_left_cancel₀ ha.ne' (by linear_combination -ox))
  have ev : v = a / y := (eq_div_iff hy.ne').mpr
    (mul_left_cancel₀ ha.ne' (by linear_combination -oy))
  rw [eu,ev,xy]
  constructor
  · intro eq
    field_simp at eq
    linear_combination y * eq
  intro eq
  field_simp
  exact mul_left_cancel₀ hy.ne' (by linear_combination eq)

private theorem join_index {S T : AddSubgroup Λ} [S.FiniteIndex] [T.FiniteIndex] :
    Real.log (S ⊔ T).index = Real.log T.index ↔ S ≤ T := by
  have _ : (S ⊔ T).FiniteIndex := AddSubgroup.finiteIndex_of_le (H := T) le_sup_right
  constructor
  · intro h
    have eq : (S ⊔ T).index = T.index := Nat.cast_inj (R := ℝ) |>.mp
      (Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (AddSubgroup.index_pos (H := S ⊔ T))))
        (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (AddSubgroup.index_pos (H := T)))) h)
    have z := AddSubgroup.relIndex_mul_index (H := T) (K := S ⊔ T) le_sup_right
    rw [eq] at z
    have one : T.relIndex (S ⊔ T) = 1 :=
      mul_right_cancel₀ AddSubgroup.index_ne_zero (z.trans (one_mul T.index).symm)
    exact le_sup_left.trans (AddSubgroup.relIndex_eq_one.mp one)
  exact fun le => by rw [sup_eq_right.mpr le]

include b hp

theorem order (H J : AddSubgroup Λ) [H.FiniteIndex] [J.FiniteIndex] :
    precedes (mark lim sym p ⊤) (mark lim sym p H) (mark lim sym p J) ↔ H ≤ J := by
  let r (S : AddSubgroup Λ) := √(Real.log (doubled S).index)
  have pos (S : AddSubgroup Λ) [S.FiniteIndex] : 0 < r S :=
    Real.sqrt_pos.mpr (Real.log_pos (Nat.one_lt_cast.mpr (large b S)))
  have _ := finite b ⊤
  have _ := finite b H
  have _ := finite b J
  have d (S : AddSubgroup Λ) [S.FiniteIndex] :
      r ⊤ ^ 2 = r ⊤ * r S * Real.cos
        (Real.pi * dist (mark lim sym p ⊤) (mark lim sym p S)) := by
    have _ := finite b S
    have le : doubled S ≤ doubled ⊤ := AddSubgroup.prod_mono_left _ le_top
    have z := index_angle lim sym hp _ _ (large b ⊤) (large b S)
    rw [sup_eq_left.mpr le] at z
    unfold r
    rw [Real.sq_sqrt (Real.log_natCast_nonneg _)]
    exact z
  unfold precedes
  rw [cancel (w := Real.cos (Real.pi * dist (mark lim sym p H) (mark lim sym p J)))
    (pos ⊤) (pos H) (pos J) (d H) (d J)
    (index_angle lim sym hp _ _ (large b H) (large b J))]
  unfold r
  rw [Real.sq_sqrt (Real.log_natCast_nonneg _),join_index]
  exact ⟨fun le x hx => (le (show (x,0) ∈ doubled H from ⟨hx,zero_mem _⟩)).1,
    fun le => AddSubgroup.prod_mono_left _ le⟩

end HeightGeometry.Marks
