import DegreePerturbation

/-!
# First variation of the least rank bound

The scalar value uses independent subobjects at each price of rank.
The lower estimate needs sharpness only for nested choices at zero.
A test in the opposite direction supplies the missing inequality.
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
  {u : ℕ → RealFiltration L} {z : Ultrapower (RealFiltration L)}

/-- The least bound on the independent tests.
The formula is used only for a nonempty set bounded below. -/
def rankValue (D : Set L) (g : ℕ → L → ℝ) : ℝ :=
  sInf {b : ℝ | RankBound D g b}

theorem rank_value_eq (mem : p ∈ degreeSupport D g) (bot : ∀ k, g k ⊥ = 0)
    (sharp : ∀ b : ℝ, FlagBound D g b → ‖p‖^2 ≤ b) :
    rankValue D g = ‖p‖^2 := by
  exact IsLeast.csInf_eq ⟨rank_bound_of_member mem le_rfl,
    fun _ (h : RankBound D g _) => sharp _ (h.nested bot)⟩

private theorem balance_tilts {s r c : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (up : FlagBound D (perturb g u s) b) (down : FlagBound D (perturb g u (-r)) c) :
    FlagBound D g ((r*b + s*c)/(r+s)) := by
  intro m hm R w hw ok ε pos
  filter_upwards [up hm hw ok pos,down hm hw ok pos] with k l h
  rw [perturb_flag _ _ _ (hw k).isFinite] at l h
  rw [← sub_le_iff_le_add,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left l hr.le,mul_le_mul_of_nonneg_left h hs]

theorem rank_lower (mem : p ∈ degreeSupport D g) (bot : ∀ k, g k ⊥ = 0)
    (sharp : ∀ b : ℝ, FlagBound D g b → ‖p‖^2 ≤ b)
    (hu : Represents u z) {s : ℝ} (hs : 0 ≤ s) (h : RankBound D (perturb g u s) b) :
    ‖p‖^2 + 2*s*⟪p,z⟫ ≤ b := by
  have up : FlagBound D (perturb g u s) b := h.nested (by intro k; simp [perturb,bot,inner_indicator_bot])
  have t : Tendsto (fun r : ℝ => b + s*r*‖z‖^2) (𝓝[>] 0) (𝓝 b) := by
    have cont : Continuous (fun r : ℝ => b + s*r*‖z‖^2) := by fun_prop
    simpa using cont.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  apply ge_of_tendsto t
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have down : FlagBound D (perturb g u (-r)) (dist p (r.toNNReal • z)^2) := by
    have eq : (↑r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr.le
    have d : FlagBound D (perturb g u (-↑r.toNNReal)) (dist p (r.toNNReal • z)^2) :=
      negative_test mem bot hu r.toNNReal
    rw [eq] at d
    exact @d
  have le := (le_div_iff₀ (by positivity)).mp (sharp _ (balance_tilts hs hr up down))
  rw [dist_sq_eq,CatZeroCone.norm_smul,CatZeroCone.inner_smul_right,Real.coe_toNNReal _ hr.le] at le
  apply le_of_mul_le_mul_left _ hr
  linarith only [le]

theorem rank_variation (inh : D.Nonempty) (mem : p ∈ degreeSupport D g)
    (bot : ∀ k, g k ⊥ = 0) (sharp : ∀ b : ℝ, FlagBound D g b → ‖p‖^2 ≤ b)
    (hu : Represents u z) {s : ℝ} (hs : 0 ≤ s) :
    rankValue D (perturb g u s) ∈ Set.Icc (‖p‖^2 + 2*s*⟪p,z⟫)
      (‖p‖^2 + 2*s*⟪p,z⟫ + s^2*‖z‖^2) := by
  have lower : ∀ b ∈ {b | RankBound D (perturb g u s) b}, ‖p‖^2 + 2*s*⟪p,z⟫ ≤ b :=
    fun _ h => rank_lower mem bot sharp hu hs h
  have high : RankBound D (perturb g u s) (‖p‖^2 + 2*s*⟪p,z⟫ + s^2*‖z‖^2) := by
    have pz := positive_support inh mem hu s.toNNReal
    rw [Real.coe_toNNReal _ hs] at pz
    apply rank_bound_of_member pz
    rw [norm_coneAdd_sq,CatZeroCone.norm_smul,CatZeroCone.inner_smul_right,Real.coe_toNNReal _ hs]
    exact le_of_eq (by ring)
  exact ⟨le_csInf ⟨_,high⟩ lower,csInf_le ⟨_,lower⟩ high⟩

theorem rank_derivative (inh : D.Nonempty) (mem : p ∈ degreeSupport D g)
    (bot : ∀ k, g k ⊥ = 0) (sharp : ∀ b : ℝ, FlagBound D g b → ‖p‖^2 ≤ b)
    (hu : Represents u z) :
    Tendsto (fun s => (rankValue D (perturb g u s) - rankValue D g) / (2*s))
      (𝓝[>] 0) (𝓝 ⟪p,z⟫) := by
  rw [rank_value_eq mem bot sharp]
  have t : Tendsto (fun s : ℝ => ⟪p,z⟫ + s*‖z‖^2/2) (𝓝[>] 0) (𝓝 ⟪p,z⟫) := by
    have cont : Continuous (fun s : ℝ => ⟪p,z⟫ + s*‖z‖^2/2) := by fun_prop
    simpa using cont.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with s hs
    change 0 < s at hs
    rw [le_div_iff₀ (by positivity)]
    linarith only [(rank_variation inh mem bot sharp hu hs.le).1]
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  change 0 < s at hs
  rw [div_le_iff₀ (by positivity)]
  linarith only [(rank_variation inh mem bot sharp hu hs.le).2]

end HeightGeometry
