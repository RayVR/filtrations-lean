import DegreeGradient

/-!
# Equivalent bounds for a degree with exchange

The existence of a uniform bound on the single subobject tests
is equivalent to the existence of a support point of that size.
A linear estimate on finite flags suffices for both.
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
  {x y : RealFiltration L} {R : ℝ} {w v : ℕ → RealFiltration L}

namespace Degree

theorem bound_of_linear {C : ℝ}
    (linear : ∀ (v : ℕ → RealFiltration L) (p : V) (R : ℕ), Represents v p →
      (∀ k, (v k).HasIntegerJumps R) → (∀ k, (v k).StepsIn D) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, lovasz (g k) (v k) ≤ C*‖p‖ + ε) :
    FlagBound D g (C^2) := by
  intro m hm R v hv ok ε pos
  have test : Test D v :=
    ⟨⟨R,by positivity,fun k => (hv k).isBounded⟩,fun k => (hv k).isFinite,ok⟩
  let p := ofFamily U v
  let δ := ε/(4*m)
  have hd : 0 < δ := by unfold δ; positivity
  have eq : δ*(4*m) = ε := div_mul_cancel₀ _ (by positivity)
  have near := test.represents.tendsto_norm.pow 2
  filter_upwards [linear v p R test.represents hv ok δ hd,
    near.eventually_const_le (sub_lt_self _ (half_pos pos))] with k high low
  linarith only [low,mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) m),
    eq,sq_nonneg (‖p‖-m*C)]

theorem exchange_pairing (A B : L) (w : RealFiltration L) :
    ⟪indicator A,w⟫ + ⟪indicator B,w⟫ ≤
      ⟪indicator (A ⊓ B),w⟫ + ⟪indicator (A ⊔ B),w⟫ := by
  simp only [inner_indicator_eq_lovasz_val_inf,lovasz,← MeasureTheory.integral_add,
    integrable_val_inf_sub]
  have integrable (S T) := (w.integrable_val_inf_sub S).add (w.integrable_val_inf_sub T)
  apply MeasureTheory.integral_mono (integrable ..) (integrable ..)
  intro a
  have le := val_inf_supermodular (w.step a) A B
  simp only [inf_comm (w.step a)] at le
  simp only [Pi.add_apply,step_zero]
  split_ifs <;> simp only [inf_top_eq,inf_bot_eq] <;>
    linarith only [le,val_sup_add_val_inf A B]

variable (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
  (meet : ∀ A ∈ D, ∀ B ∈ D, A ⊓ B ∈ D)
  (join : ∀ A ∈ D, ∀ B ∈ D, A ⊔ B ∈ D) (law : Exchange D g)
  (zero : ∀ k, g k ⊥ = 0)

include top bot meet join law zero in
theorem flag_iff_support :
    FlagBound D g b ↔ ∃ p ∈ degreeSupport D g, ‖p‖^2 ≤ b := by
  constructor
  · intro h
    obtain ⟨p,mem,_,sharp⟩ := gradient top bot meet join law zero h
    exact ⟨p,mem,sharp _ h⟩
  rintro ⟨_,mem,le⟩
  exact (rank_bound_of_member mem le).nested zero

include top bot meet join law zero in
theorem independent_iff_nested : RankBound D g b ↔ FlagBound D g b := by
  refine ⟨fun h => h.nested zero,fun h => ?_⟩
  obtain ⟨_,mem,le⟩ := (flag_iff_support top bot meet join law zero).mp h
  exact rank_bound_of_member mem le

include top bot meet join law zero in
theorem response_iff_minimum (cap : FlagBound D g b) (z : V) :
    RankResponse D g z ↔ z ∈ degreeSupport D g ∧
      ∀ q ∈ degreeSupport D g, ‖z‖^2 ≤ ‖q‖^2 := by
  obtain ⟨p,mem,_,sharp⟩ := gradient top bot meet join law zero cap
  obtain ⟨x,hx,_,best⟩ := support_minimum (show D.Nonempty from ⟨⊤,top⟩) ⟨p,mem⟩
  have eq := (unique_minimum hx best p).mpr ⟨mem,fun q hq =>
    sharp _ ((rank_bound_of_member hq le_rfl).nested zero)⟩
  rw [← rank_recovery top mem zero sharp,eq]
  exact unique_minimum hx best z

end Degree
end HeightGeometry
