import RotationEnergy

/-!
# A mesh of binary rotations

Divide the angle from a pure copy to an arbitrary rotation
into n parts. The sum of the squared changes tends to zero.
-/

noncomputable section
open Discrete Discrete.PartitionProfile CatZeroCone
open scoped NNReal CatZeroCone RealInnerProductSpace
namespace HeightGeometry.Frame
variable {K : Type} [Field K] (G : GaussianModel K) (a b : UnitPair)
  (x y : PartitionProfile)
local notation "R(" a ")" => (Symmetry.rotation a)
local notation "u(" a "," i ")" => ((UnitPair.toFun a i : ℝ≥0) : ℝ)
local notation "cost(" a "," b ")" =>
  ((u(a,0) - u(b,0)) ^ 2 + (u(a,1) - u(b,1)) ^ 2)
local notation "f(" x ")" => (GaussianModel.filtration G x)

theorem pair_ext {a b : UnitPair} (u : u(a,0) = u(b,0)) (v : u(a,1) = u(b,1)) :
    a = b := by
  have e : a.toFun = b.toFun := funext (Fin.forall_fin_two.mpr ⟨NNReal.eq u,NNReal.eq v⟩)
  cases a
  cases b
  congr

theorem rotation_mesh (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ → UnitPair, R((p 0)) = Symmetry.copy 0 ∧ p n = a ∧
      ∀ i < n, cost((p i),(p (i+1))) ≤ 2 * (Real.pi / n)^2 := by
  let θ := Real.arccos u(a,0)
  have f : 0 ≤ θ := Real.arccos_nonneg _
  have g : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (a 0).coe_nonneg
  have t : 0 < (n : ℝ) := by exact_mod_cast hn
  let y (i : ℕ) := (min i n : ℕ) * (θ / n)
  have l (i) : 0 ≤ y i := by unfold y; positivity
  have b (i) : y i ≤ Real.pi / 2 := by
    have r : y i ≤ (n : ℝ) * (θ / n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right i n)
        (div_nonneg f t.le)
    exact r.trans ((mul_div_cancel₀ θ t.ne').le.trans g)
  let p (i : ℕ) : UnitPair :=
    ⟨![⟨Real.cos (y i),Real.cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr (by positivity)).trans (l i),b i⟩⟩,
      ⟨Real.sin (y i),Real.sin_nonneg_of_nonneg_of_le_pi
        (l i) ((b i).trans (by linarith [Real.pi_pos]))⟩],
      NNReal.eq (by
        rw [NNReal.coe_add,NNReal.coe_pow,NNReal.coe_pow,NNReal.coe_one]
        exact Real.cos_sq_add_sin_sq (y i))⟩
  have a₀ (i) : u((p i),0) = Real.cos (y i) := rfl
  have a₁ (i) : u((p i),1) = Real.sin (y i) := rfl
  have z : y 0 = 0 := by simp [y]
  have j : y n = θ := by rw [show y n = n * (θ / n) by simp [y],mul_div_cancel₀ _ t.ne']
  refine ⟨p,?_,?_,?_⟩
  · unfold Symmetry.copy
    congr 1
    apply pair_ext
    · rw [a₀,z,Real.cos_zero]
      simp
    rw [a₁,z,Real.sin_zero]
    simp
  · have e : u(a,0)^2 + u(a,1)^2 = 1 := by exact_mod_cast a.sq_add_sq
    apply pair_ext
    · rw [a₀,j]
      exact Real.cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans (a 0).coe_nonneg)
        (by nlinarith only [e,sq_nonneg (u(a,0) - 1),sq_nonneg u(a,1)])
    rw [a₁,j,show θ = Real.arccos u(a,0) from rfl,Real.sin_arccos,
      show 1 - u(a,0)^2 = u(a,1)^2 by linarith only [e],
      Real.sqrt_sq (a 1).coe_nonneg]
  intro i h
  have m : |y i - y (i+1)| ≤ Real.pi / n := by
    have e : y i - y (i+1) = -(θ / n) := by
      unfold y
      rw [min_eq_left h.le,min_eq_left h,Nat.cast_add,Nat.cast_one]
      ring
    rw [e,abs_neg,abs_of_nonneg (div_nonneg f t.le)]
    exact div_le_div_of_nonneg_right (by linarith only [g,Real.pi_pos]) t.le
  rw [a₀,a₀,a₁,a₁,two_mul]
  apply add_le_add
  · exact sq_le_sq.mpr (((Real.abs_cos_sub_cos_le ..).trans m).trans (le_abs_self _))
  exact sq_le_sq.mpr (((Real.abs_sin_sub_sin_le ..).trans m).trans (le_abs_self _))

end HeightGeometry.Frame
