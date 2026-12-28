import KernelTail
import ScalarLayer

/-!
# Change the precision of a matrix test

At depth n+k, multiplication by a scalar of order k
removes precisely the last k layers.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  {n : ℕ} [NeZero n] {k : ℕ} {a : 𝓞 F}
local notation "m" => (n+k:ℕ)
local notation "r(" j ")" => (reduction L j)
local notation "b(" I ")" => (RealFiltration.step (adicFiltration (𝓞 F) I P m) (-(m:ℝ)+n))


theorem shift_kernel [DecidableEq I] (ha : a ≠ 0) (u : divisor a v = k) :
    (⊤ : (adicQuotient (𝓞 F) P m).Sub I).infKer (a • (1 : Matrix I I (𝓞 F))) = b(I) := by
  rw [power_kernel A v I ha u (Nat.le_add_left k n),Nat.cast_add]
  congr 1
  ring

theorem scalar_kills (u : divisor a v = k) (p : Matrix H J (𝓞 F)) :
    (b(J)).map (a • p) = ⊥ := by
  classical
  let t := a • (1 : Matrix J J (𝓞 F))
  have e : (b(J)).map t ≤ ⊥ := by
    have h := map_step_adicFiltration_le (ι := J) («P» := P) m
      (divisor_kills A v u) (-(m:ℝ)+n)
    rw [adic_bot m (t := -(m:ℝ)+n+k) (by push_cast; linarith)] at h
    exact h
  rw [show a • p = p * t by simp [t,Matrix.mul_smul],← Sub.map_map,le_bot_iff.mp e,Sub.map_bot]

theorem scaled_rank (ha : a ≠ 0) (u : divisor a v = k) (p : Matrix I J (𝓞 F)) (U : A.M.Sub J) :
    (m:ℝ) * dim (((r(m)).app U).map (a • p)) =
      n * dim (((r(n)).app U).map p) := by
  classical
  let Y := ((r(m)).app U).map p
  let c := a • (1 : Matrix I I (𝓞 F))
  have w := dim_map_add_dim_infKer c Y
  rw [← meet_kernel,shift_kernel A v ha u] at w
  have t : dim (Y ⊔ b(I)) + dim (Y ⊓ b(I)) = dim Y + dim b(I) :=
    val_sup_add_val_inf _ _
  have bal := adic_length (O := 𝓞 F) («P» := P) (I := I) (Nat.le_add_right n k)
  have h : (m:ℝ) * (Fintype.card I - dim (Y ⊔ b(I))) =
      n * (Fintype.card I - dim (((r(n)).app U).map p)) := by
    unfold Y
    rw [deficit,add_ball L p U (Nat.le_add_right n k),← deficit]
  rw [show a • p = c * p by simp [c,Matrix.smul_mul],← Sub.map_map]
  change (m:ℝ) * dim (Y.map c) = _
  linarith only [h,bal,congrArg ((m:ℝ)*·) t,congrArg ((m:ℝ)*·) w]

end HeightGeometry.Tower
