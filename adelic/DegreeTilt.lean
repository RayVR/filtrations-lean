import DegreeBounds

/-!
# Adding a test direction to the degree

The rank tests at a positive parameter t use the degree
A ↦ ⟪1_A,x⟫ + t g(A). This changes the limiting cost by an
explicit affine formula on each fibre of the epigraph.
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit Filter Topology RealFiltration
  MetricLattice Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "U" => (hyperfilter ℕ)
local notation "V" => Ultrapower (RealFiltration L)

variable {D : Set L} {g : ℕ → L → ℝ} {b : ℝ}
  {p : Ultrapower (RealFiltration L)}
  {x y : Ultrapower (RealFiltration L)} {a t : ℝ}

namespace Degree

/-- Score a subobject by its contact with x and its degree. -/
def tilt (g : ℕ → L → ℝ) (x : V) (t : ℝ) (k : ℕ) (A : L) : ℝ :=
  ⟪indicator A,x.out k⟫ + t * g k A

theorem tilt_flag (g : ℕ → L → ℝ) (x : V) (t : ℝ) (k : ℕ) {w : RealFiltration L}
    (fin : w.IsFinite) :
    lovasz (tilt g x t k) w = ⟪w,x.out k⟫ + t * lovasz (g k) w := by
  rw [inner_eq_lovasz,← lovasz_const_mul,← fin.lovasz_add]
  rfl

theorem Exchange.tilt (law : Exchange D g) (x : V) {t : ℝ} (ht : 0 < t) :
    Exchange D (Degree.tilt g x t) := by
  intro ε pos
  filter_upwards [law (ε/t) (by positivity)] with k hk
  intro A ha B hb
  have scaled := mul_le_mul_of_nonneg_left (hk A ha B hb) ht.le
  rw [mul_add,mul_add,mul_add,mul_div_cancel₀ _ ht.ne'] at scaled
  unfold Degree.tilt
  linarith only [scaled,exchange_pairing A B (x.out k)]

theorem tilt_test (ht : 0 < t) :
    (y,b) ∈ witnesses D (tilt g x t) ↔ (y,(b+⟪y,x⟫)/t) ∈ witnesses D g := by
  constructor
  · rintro ⟨w,rep,hw,low⟩
    refine ⟨w,rep,hw,fun ε pos => ?_⟩
    have small := half_pos (mul_pos ht pos)
    filter_upwards [low _ small,(rep.tendsto_inner x.represents_out).eventually_le_const
      (lt_add_of_pos_right _ small)] with k l h
    rw [tilt_flag _ _ _ _ (hw.finite k)] at l
    rw [← neg_div,div_le_iff₀ ht]
    linarith only [l,h]
  rintro ⟨w,rep,hw,low⟩
  refine ⟨w,rep,hw,fun ε pos => ?_⟩
  filter_upwards [low (ε/2/t) (by positivity),(rep.tendsto_inner x.represents_out).eventually_const_le
    (sub_lt_self _ (half_pos pos))] with k l h
  rw [← neg_div,div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne'] at l
  rw [tilt_flag _ _ _ _ (hw.finite k)]
  linarith only [l,h]

theorem tilt_epigraph (ht : 0 < t) :
    (y,b) ∈ closure (witnesses D (tilt g x t)) ↔
      (y,(b+⟪y,x⟫)/t) ∈ closure (witnesses D g) := by
  let f (z : V × ℝ) := (z.1,(z.2+⟪z.1,x⟫)/t)
  let j (z : V × ℝ) := (z.1,t*z.2-⟪z.1,x⟫)
  have cf : Continuous f := by unfold f; fun_prop
  have cj : Continuous j := by unfold j; fun_prop
  have first : Set.MapsTo f (witnesses D (tilt g x t)) (witnesses D g) :=
    fun _ h => (tilt_test ht).mp h
  have second : Set.MapsTo j (witnesses D g) (witnesses D (tilt g x t)) := by
    rintro ⟨p,c⟩ h
    apply (tilt_test ht).mpr
    simpa only [j,sub_add_cancel,mul_div_cancel_left₀ _ ht.ne'] using! h
  refine ⟨fun h => first.closure cf h,fun h => ?_⟩
  simpa only [j,mul_div_cancel₀ _ ht.ne',add_sub_cancel_right] using second.closure cj h

theorem raise {b c : ℝ} (h : (x,b) ∈ closure (witnesses D g)) (le : b ≤ c) :
    (x,c) ∈ closure (witnesses D g) := by
  let f (z : V × ℝ) := (z.1,z.2+(c-b))
  have ct : Continuous f := by unfold f; fun_prop
  have incl : Set.MapsTo f (witnesses D g) (witnesses D g) := by
    rintro ⟨p,d⟩ ⟨w,rep,hw,low⟩
    refine ⟨w,rep,hw,fun ε pos => ?_⟩
    filter_upwards [low ε pos] with k hk
    change -(d+(c-b)) ≤ _
    linarith only [hk,le]
  simpa only [f,add_sub_cancel] using incl.closure ct h

end Degree
end HeightGeometry
