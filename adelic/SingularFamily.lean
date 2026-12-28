import PositiveSteps
import FlagProduct

/-!
# A continuum of orthogonal singular elements

Use jumps of size t^n, where t > 1, on steps of rank r/t^(2n).
Each squared norm is r and the mean tends to zero. The pairing
of the sequences for s < t is at most r(s/t)^n.
-/

noncomputable section
open RealFiltration CatZeroCone CatZeroCone.Ultralimit MetricLattice
  Filter Topology Discrete Discrete.PartitionProfile ValuedModule
open scoped NNReal RealInnerProductSpace
open CompleteMetricLattice

namespace JetGeometry
variable {L : Type*} [CompleteMetricLattice L]
local notation "V" => Ultrapower (RealFiltration L)
local notation "J" => Set.Ioi (1 : ℝ≥0)

theorem singular_family_of_interval {r : ℝ} (hr : 0 < r)
    (rank : ∀ t ∈ Set.Ioc 0 r, ∃ S : L, val S = t) :
    ∃ y : J → V, (∀ s, boundedPart (y s) = 0 ∧ ‖y s‖^2 = r) ∧
      ∀ s t, s ≠ t → ⟪y s,y t⟫ = 0 := by
  have big (t : J) : 1 < (t.val : ℝ) := NNReal.one_lt_coe.mpr t.property
  have pos (t : J) : 0 < (t.val : ℝ) := zero_lt_one.trans (big t)
  have mem (t : J) (n : ℕ) : r / ((t.val:ℝ)^n)^2 ∈ Set.Ioc 0 r :=
    ⟨div_pos hr (pow_pos (pow_pos (pos t) _) _),
      div_le_self hr.le (one_le_pow₀ (one_le_pow₀ (big t).le))⟩
  choose S w using fun (t : J) (n : ℕ) => rank _ (mem t n)
  let u (t : J) (n : ℕ) := t.val^n • indicator (S t n)
  have size (t : J) (n : ℕ) : ‖u t n‖^2 = r := by
    have nz := (pos t).ne'
    rw [← inner_self]
    simp only [u,inner_smul_smul,inner_indicator_indicator,inf_idem,w,NNReal.coe_pow]
    field_simp
  let y (t : J) : V := ofFamily (hyperfilter ℕ) (u t)
  have h (t : J) : Represents (u t) (y t) := by
    refine ⟨isBoundedUnder_of_eventually_le (a := Real.sqrt r) (Eventually.of_forall fun n => ?_),rfl⟩
    exact (sq_le_sq₀ (CatZeroCone.norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rw [size,Real.sq_sqrt hr.le])
  have decay {s t : ℝ} (hs : 0 < s) (lt : s < t) :
      Tendsto (fun n : ℕ => r * (s/t)^n) (hyperfilter ℕ) (𝓝 0) := by
    have b := hs.trans lt
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hs b).le
      ((div_lt_one b).mpr lt)
    simpa only [mul_zero] using (lim.const_mul r).mono_left Nat.hyperfilter_le_atTop
  have pure (t : J) : boundedPart (y t) = 0 := by
    have m : (y t).mean = 0 := by
      refine tendsto_nhds_unique (h t).tendsto_mean
        ((decay zero_lt_one (big t)).congr fun n => ?_)
      have nz := (pos t).ne'
      dsimp only [u]
      rw [mean_smul,mean_indicator,w,NNReal.coe_pow,div_pow,one_pow]
      field_simp
    have le : 0 ≤ y t := by
      refine Represents.zero.le (h t) fun n => ?_
      have b : 0 ≤ indicator (S t n) := by
        intro a
        rw [step_zero,step_indicator]
        split_ifs <;> first | exact le_rfl | exact bot_le
      simpa only [smul_zero] using RealFiltration.smul_le_smul_of_le (t.val^n) b
    have m0 : Ultralimit.mean (0 : V) = 0 := CatZeroCone.inner_zero_left _
    exact (ordered_mean le (m0.trans m.symm)).symm.trans boundedPart_zero
  have orth (s t : J) (lt : s < t) : ⟪y s,y t⟫ = 0 := by
    have b : (s.val:ℝ) < t.val := by exact_mod_cast (show s.val < t.val from lt)
    refine tendsto_nhds_unique ((h s).tendsto_inner (h t))
      (squeeze_zero' ?_ ?_ (decay (pos s) b))
    · refine Eventually.of_forall fun n => ?_
      simp only [u,inner_smul_smul,inner_indicator_indicator]
      exact mul_nonneg (by positivity) (val_nonneg _)
    refine Eventually.of_forall fun n => ?_
    simp only [u,inner_smul_smul,inner_indicator_indicator,NNReal.coe_pow]
    have nz := (pos t).ne'
    refine (mul_le_mul_of_nonneg_left (val_mono inf_le_right) (by positivity)).trans_eq ?_
    rw [w,div_pow]
    field_simp
  refine ⟨y,fun t => ⟨pure t,tendsto_nhds_unique ((h t).tendsto_norm.pow 2)
    (tendsto_const_nhds.congr fun n => (size t n).symm)⟩,fun s t ne => ?_⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact orth s t lt
  exact (CatZeroCone.inner_comm ..).trans (orth t s gt)

theorem singular_family {K : Type} [Field K] (G : GaussianModel K) :
    ∃ (r : ℝ) (y : J → Ultrapower G.M.Filtration), 0 < r ∧
      (∀ s, boundedPart (y s) = 0 ∧ ‖y s‖^2 = r) ∧ ∀ s t, s ≠ t → ⟪y s,y t⟫ = 0 := by
  have ne : G.filtration (block 1 {(2,0)}) ≠ 0 := by
    intro eq
    have pos := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_eq G.norm_sq_eq.symm
    simp [eq] at pos
  obtain ⟨r,hr,range⟩ := rank_interval G _ ne
  obtain ⟨y,h,k⟩ := singular_family_of_interval (L := G.M.Sub Unit) hr fun t ht => by
    obtain ⟨a,_,ha⟩ := range t ht
    exact ⟨_,ha⟩
  exact ⟨r,y,hr,h,k⟩

end JetGeometry
