import AlphabetCoupling

/-!
# Compare information points of different alphabet sizes

After separate changes of frame, the distance is bounded
in terms of the difference of the two entropies.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Finset ModP ModP.EntropyCone CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace HeightGeometry.Entropy
variable {m n : ℕ} {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
  (X : Type*) [CatZeroCone X] [EntropyCone X]

omit [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] in
theorem dist_through {u : SampleSpace → α} {z : SampleSpace → β}
    (hz : DependsOnFinite z) (hu : DependsOnFinite u) (e : u.FactorsThrough z) :
    dist (info X z) (info X u) ^ 2 ≤ entropy z - entropy u := by
  have le := norm_sq_le_inner_info (X := X) hz e
  rw [dist_sq_eq,norm_info_sq hz,norm_info_sq hu]
  rw [norm_info_sq hu] at le
  linarith only [le]

theorem uniform_entropy {u : SampleSpace → α} (hu : Uniform u) :
    entropy u = Real.log (Fintype.card α) := by
  have b := IsBalanced.of_bijective (bijective_id (α := α))
  exact (hu.entropy_comp id).trans b.entropy_eq

theorem log_excess {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a+b) - Real.log a ≤ Real.log 2 + |Real.log a - Real.log b| := by
  have e : Real.log (a+b) ≤ Real.log 2 + Real.log (max a b) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith [le_max_left a b,le_max_right a b])
  rcases le_total b a with h|h
  · rw [max_eq_left h] at e
    linarith [abs_nonneg (Real.log a - Real.log b)]
  rw [max_eq_right h] at e
  linarith [neg_le_abs (Real.log a - Real.log b)]

theorem coupled_distance {u : SampleSpace → α} {v : SampleSpace → β}
    (hu : Uniform u) (hv : Uniform v) :
    ∃ g l : LocalPerm, dist (g • info X u) (l • info X v) ≤
      2 * Real.sqrt (Real.log 2 + |Real.log (Fintype.card α) - Real.log (Fintype.card β)|) := by
  obtain ⟨a,b,ha,hb,hz,h⟩ := alphabet_coupling α β
  obtain ⟨g,e⟩ := hu.exists_smul_eq ha
  obtain ⟨l,f⟩ := hv.exists_smul_eq hb
  refine ⟨g,l,?_⟩
  rw [smul_info _ hu.dependsOnFinite,smul_info _ hv.dependsOnFinite,e,f,two_mul]
  refine (dist_triangle _ (info X (pair a b)) _).trans (add_le_add ?_ ?_)
  · rw [dist_comm]
    have s := dist_through X hz ha.dependsOnFinite (fun _ _ e => congrArg Prod.fst e)
    rw [uniform_entropy ha] at s
    exact Real.le_sqrt_of_sq_le (s.trans ((sub_le_sub h le_rfl).trans
      (log_excess (by positivity) (by positivity))))
  have s := dist_through X hz hb.dependsOnFinite (fun _ _ e => congrArg Prod.snd e)
  rw [uniform_entropy hb] at s
  rw [add_comm (Fintype.card α:ℝ)] at h
  rw [abs_sub_comm]
  exact Real.le_sqrt_of_sq_le (s.trans ((sub_le_sub h le_rfl).trans
    (log_excess (by positivity) (by positivity))))

end HeightGeometry.Entropy
