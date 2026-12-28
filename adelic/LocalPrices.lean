import JointBounds

/-!
# Finite local data for the joint bounds

One set of primes and one truncation depth suffice for each
test. The tests range over all such sets and depths.
-/

noncomputable section
open NumberField Discrete ValuedModule GaussianModel GaussianModel.Definable
  FreeAbelianGroup AdelicModel RankModule Finset IsDedekindDomain Filter Topology
open scoped NNReal

namespace HeightGeometry.Prices

variable {K : Type} [Field K] [NumberField K] (J : Gaussian.LocalLogVolumeFamily K)

local notation "L₀" => (J.localLattices : GlobalLattices J.model)
local notation "D₀" => J.model.Definable
variable {ι I : Type} [Fintype ι] [Fintype I]
variable {η₀ : J.model.Definable → ℝ} (base : Allowed J.localLattices η₀)
  {B : I → J.model.M.Sub ι}

local notation "places" => Finset (HeightOneSpectrum (𝓞 K))

variable {A : AdelicModel K} {S : A.M.Sub ι}

/-- The contribution at finitely many primes and finite depth. -/
def truncated (P : A.Presentation S) (s : places) (n : ℕ) : ℝ :=
  A.lattices.index s n P.p P.A.sub - Real.log P.q * dim S

theorem truncated_le (P : A.Presentation S) (s : places) (n : ℕ) :
    truncated P s n ≤ fixed P := by
  unfold truncated fixed
  refine sub_le_sub ?_ le_rfl
  apply le_trans _ (sum_le_hasSum s (fun v _ => P.mul_index_nonneg v) P.hasSum_index)
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (le_ciSup (P.hasFiniteIndex v) n) v.normalizedLogNorm_pos.le

private def partialCost (P : A.Presentation S) (s : places) : ℝ :=
  (∑ v ∈ s, v.normalizedLogNorm * (A.lattices v).index P.p P.A.sub) - Real.log P.q * dim S

private theorem full_limit (P : A.Presentation S) :
    Tendsto (partialCost P) atTop (𝓝 (fixed P)) := by
  have lim : Tendsto (fun s : places => ∑ v ∈ s,
      v.normalizedLogNorm * (A.lattices v).index P.p P.A.sub) atTop (𝓝 P.index) :=
    P.hasSum_index
  exact lim.sub_const _

private theorem partial_limit (P : A.Presentation S) (s : places) :
    Tendsto (truncated P s) atTop (𝓝 (partialCost P s)) :=
  (tendsto_finsetSum s fun v _ => (tendsto_atTop_ciSup
    ((A.lattices v).truncatedIndex_mono _ _) (P.hasFiniteIndex v)).const_mul
      v.normalizedLogNorm).sub_const _

theorem fixed_iff {Z : I → A.M.Sub ι} (P : ∀ i, A.Presentation (Z i)) (b : ℝ) :
    (∑ i, fixed (P i)) ≤ b ↔
    ∀ (s : places) (n : ℕ), (∑ i, truncated (P i) s n) ≤ b := by
  refine ⟨fun h s n => (sum_le_sum fun i _ => truncated_le (P i) s n).trans h,fun test => ?_⟩
  refine le_of_tendsto' (tendsto_finsetSum univ fun i _ => full_limit (P i)) fun s => ?_
  exact le_of_tendsto' (tendsto_finsetSum univ fun i _ => partial_limit (P i) s) (test s)

theorem joint_local (l : ι → ℝ) (inside : ∀ i, IsDefinableFrom J.model.steps (B i)) (b : ℝ) :
    (∀ η, ∀ h : Allowed L₀ η, (∑ i, (realize J h).boxDeg l (B i)) ≤ b) ↔
    ∀ P : ∀ i, {P : (realize J base).Presentation (B i) // P.FitsIn l},
      ∀ (s : places) (n : ℕ), ∀ ε : ℝ, 0 < ε →
        ∃ c ∈ averages (equations L₀) (∑ i, difference (P i).1),
          c + ∑ i, truncated (P i).1 s n < b + ε := by
  rw [joint_bound J base l inside b]
  apply forall_congr'
  intro P
  let x := ∑ i, difference (P i).1
  let u := supportValue (equations L₀) x
  have ok : Consistent (equations L₀) := equations_consistent.mpr J.hadamardBound
  rw [← le_sub_iff_add_le',fixed_iff (fun i => (P i).1)]
  refine forall_congr' fun s => forall_congr' fun n => ?_
  constructor
  · intro le ε pos
    obtain ⟨c,hc,near⟩ := exists_lt_of_csInf_lt ((equations_total L₀).nonempty x)
      (show sInf (averages (equations L₀) x) < u+ε from lt_add_of_pos_right u pos)
    exact ⟨c,hc,by unfold u x at near; linarith! only [le,near]⟩
  intro test
  obtain ⟨φ,hφ,hit⟩ := sharp (equations_total L₀) ok x
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨c,hc,hcost⟩ := test ε pos
  have le := hφ.lower x hc
  rw [hit] at le
  unfold x at le
  linarith! only [hcost,le]

end HeightGeometry.Prices
