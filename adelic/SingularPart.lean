import BoundedShift

/-!
# The part supported on jumps that escape every finite bound

Clamp zero to the interval between the two translates of a flag
by ±n. The result has the same pairing difference as the flag.
Its projection tends to zero, so the clamped flags are Cauchy.
-/

noncomputable section
open RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology IsSortingLattice
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "V" => Ultrapower (RealFiltration L)
local notation "C(" a ")" => ofConst (hyperfilter ℕ) (RealFiltration.const (L := L) a)

theorem shift_mono (x : V) {a b : ℝ} (h : a ≤ b) : x.shift a ≤ x.shift b :=
  monotone_coneAdd x ((Represents.const _).le (.const _) fun _ => const_mono h)

private theorem slide (a : ℝ) : Monotone (fun x : V => x.shift a) := by
  intro x y le
  simpa only [Ultralimit.shift,coneAdd_comm C(a)] using monotone_coneAdd C(a) le

private theorem cancel (a : ℝ) : C(a).shift (-a) = 0 := by
  exact probe_ext fun z => by
    rw [Ultralimit.inner_shift,CatZeroCone.inner_comm,inner_constant,
      CatZeroCone.inner_zero_right,neg_mul,add_neg_cancel]

/-- The nearest jump to zero in the interval of radius n. -/
private def outside (x : V) (n : ℕ) : V := 0 ⊓ x.shift n ⊔ x.shift (-n)

private theorem between (x : V) (n : ℕ) :
    x.shift (-n) ≤ outside x n ∧ outside x n ≤ x.shift n :=
  ⟨le_sup_right,sup_le inf_le_right (shift_mono x (neg_le_self (Nat.cast_nonneg _)))⟩

private theorem annihilate (x : V) (n : ℕ) : outside (x.truncate n) n = 0 := by
  have b : C(-(n:ℝ)) ≤ x.truncate n ∧ x.truncate n ≤ C((n:ℝ)) := by
    simpa using x.smul_truncate_mem_Icc (ϱ := 1) (r := n) (R := n) (by simp)
  have lo : (x.truncate n).shift (-n) ≤ 0 :=
    (slide _ b.2).trans_eq (cancel _)
  have hi : 0 ≤ (x.truncate n).shift n := by
    simpa only [neg_neg] using (cancel (L := L) (-(n:ℝ))).symm.trans_le
      (slide (- -(n:ℝ)) b.1)
  rw [outside,inf_eq_left.mpr hi,sup_eq_left.mpr lo]

private theorem small_outside (x : V) :
    Tendsto (fun n => boundedPart (outside x n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => dist (boundedPart x) (x.truncate n)) atTop (𝓝 0) :=
    (tendsto_const_nhds.dist (tendsto_boundedPart x)).trans_eq (by rw [dist_self])
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) ?_ ((lim.add lim).trans_eq (by rw [add_zero])))
  intro n
  have small (a : ℝ) : dist ((boundedPart x).shift a) ((x.truncate n).shift a) ≤
      dist (boundedPart x) (x.truncate n) := dist_coneAdd_right_le ..
  have eq : boundedPart (outside x n) = outside (boundedPart x) n := by
    rw [outside,boundedPart_sup,boundedPart_inf,boundedPart_zero,boundedPart_shift,
      boundedPart_shift,outside]
  rw [eq,← annihilate x n]
  apply (dist_sup_le ..).trans
  exact add_le_add ((dist_inf_le ..).trans (by rw [dist_self,zero_add]; exact small _)) (small _)

private theorem outside_eq (x : V) (n : ℕ) (z : V) :
    ⟪z,outside x n⟫ - ⟪z,boundedPart (outside x n)⟫ = ⟪z,x⟫ - ⟪z,boundedPart x⟫ :=
  bounded_change (between x n).1 (between x n).2 z

private theorem outside_cauchy (x : V) : CauchySeq (outside x) := by
  have c := Metric.cauchySeq_iff.mp (small_outside x).cauchySeq
  refine Metric.cauchySeq_iff.mpr fun ε h => ?_
  obtain ⟨n,ok⟩ := c ε h
  refine ⟨n,fun i hi j hj => ?_⟩
  rw [projection_distance (x := outside x i) (y := outside x j)
    (fun z => (outside_eq x j z).trans (outside_eq x i z).symm)]
  exact ok i hi j hj

/-- The complementary part of a limit filtration. -/
def singularPart (x : V) : V := limUnder atTop (outside x)

theorem tendsto_singularPart (x : V) :
    Tendsto (fun n : ℕ => 0 ⊓ x.shift n ⊔ x.shift (-n)) atTop (𝓝 (singularPart x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (outside_cauchy x))

theorem singularPart_approximation (x : V) :
    ∃ y : ℕ → V, Tendsto y atTop (𝓝 (singularPart x)) ∧
      ∀ n : ℕ, x.shift (-n) ≤ y n ∧ y n ≤ x.shift n :=
  ⟨outside x, tendsto_singularPart x, between x⟩

theorem boundedPart_singularPart (x : V) : boundedPart (singularPart x) = 0 :=
  tendsto_nhds_unique ((continuous_boundedPart.tendsto _).comp (tendsto_singularPart x))
    (small_outside x)

/-- The pairing against any probe splits exactly. -/
theorem singularPart_pairing (z x : V) :
    ⟪z,singularPart x⟫ = ⟪z,x⟫ - ⟪z,boundedPart x⟫ := by
  have lim := (show Continuous (fun y : V => ⟪z,y⟫) by fun_prop).tendsto
  have h := (lim _ |>.comp (tendsto_singularPart x)).sub (lim _ |>.comp (small_outside x))
  rw [CatZeroCone.inner_zero_right,sub_zero] at h
  exact tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
    (Eventually.of_forall fun n => outside_eq x n z)

theorem singularPart_shift_bounds {x y : V} {a b : ℝ}
    (low : x.shift a ≤ y) (high : y ≤ x.shift b) :
    singularPart y = singularPart x :=
  probe_ext fun z => by
    rw [singularPart_pairing,singularPart_pairing,bounded_change low high]

end JetGeometry
