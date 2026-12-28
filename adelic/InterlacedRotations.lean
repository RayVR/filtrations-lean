import RotationMesh

/-!
# Shift a list of rotation angles by one position

For a path a₀, …, aₙ use the same intermediate symmetries.
Compare the list a₀, …, aₙ₋₁ with the list a₁, …, aₙ.
The cost is a sum of squared increments. It tends to zero
on a uniform angular mesh.
-/

noncomputable section
open Filter Discrete Discrete.PartitionProfile CatZeroCone
open scoped NNReal CatZeroCone RealInnerProductSpace
namespace HeightGeometry.Frame
variable {K : Type} [Field K] (G : GaussianModel K) (a b : UnitPair)
  (x y : PartitionProfile)
local notation "R(" a ")" => (Symmetry.rotation a)
local notation "u(" a "," i ")" => ((UnitPair.toFun a i : ℝ≥0) : ℝ)
local notation "cost(" a "," b ")" =>
  ((u(a,0) - u(b,0)) ^ 2 + (u(a,1) - u(b,1)) ^ 2)
local notation "f(" x ")" => (GaussianModel.filtration G x)

theorem rotation_chain (p : ℕ → UnitPair) (δ : ℝ) (n : ℕ)
    (h : ∀ i < n, cost((p i),(p (i+1))) ≤ δ) :
    ∃ σ : Symmetry, ∀ x y : PartitionProfile,
      dist f(((R((p 0)) * σ) • x)) f(((σ * R((p n))) • y)) ^ 2 ≤
        dist f(x) f(y) ^ 2 + n * δ * ‖f(x)‖ * ‖f(y)‖ := by
  induction n with
  | zero =>
    refine ⟨1,fun x y => ?_⟩
    rw [mul_one,one_mul,← GaussianModel.symmetry_smul_filtration,
      ← GaussianModel.symmetry_smul_filtration]
    simp
  | succ n ih =>
    obtain ⟨σ,q⟩ := ih (fun i k => h i (k.trans (Nat.lt_succ_self n)))
    refine ⟨σ * R((p n)),fun x y => ?_⟩
    rw [← mul_assoc,mul_smul,mul_smul (σ * _)]
    refine (q (R((p n)) • x) (R((p (n+1))) • y)).trans ?_
    have m := rotation_energy G (p n) (p (n+1)) x y
    have r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h n (Nat.lt_succ_self n)) (norm_nonneg f(x))) (norm_nonneg f(y))
    have e (s : Symmetry) (x : PartitionProfile) : ‖f((s • x))‖ = ‖f(x)‖ := by
      rw [← GaussianModel.symmetry_smul_filtration,norm_group_smul]
    rw [e,e,Nat.cast_add,Nat.cast_one]
    linarith only [m,r]

theorem interlaced (n : ℕ) :
    ∃ σ : Symmetry, ∀ x : PartitionProfile,
      dist f(((Symmetry.copy 0 * σ) • x)) f(((σ * R(a)) • x)) ^ 2 ≤
        2 * Real.pi ^ 2 * ‖f(x)‖ ^ 2 / (n + 1) := by
  obtain ⟨p,l,r,b⟩ := rotation_mesh a (n+1) (Nat.succ_pos n)
  obtain ⟨σ,e⟩ := rotation_chain G p _ _ b
  rw [l,r] at e
  refine ⟨σ,fun x => (e x x).trans_eq ?_⟩
  rw [dist_self,Nat.cast_add,Nat.cast_one]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem shift_limit :
    ∃ σ : ℕ → Symmetry, ∀ x : PartitionProfile,
      Filter.Tendsto (fun n =>
        dist f(((Symmetry.copy 0 * σ n) • x)) f(((σ n * R(a)) • x)))
        Filter.atTop (nhds 0) := by
  choose σ e using interlaced G a
  refine ⟨σ,fun x => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε h
  have t : Filter.Tendsto (fun n : ℕ => 2 * Real.pi ^ 2 * ‖f(x)‖ ^ 2 / (n + 1))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (eventually_lt_nhds (pow_pos h 2))] with n u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact lt_of_pow_lt_pow_left₀ 2 h.le ((e n x).trans_lt u)

end HeightGeometry.Frame
