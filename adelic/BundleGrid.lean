import LayerPairing
import HNProjection

/-!
# From a degree bound to a grid of single subbundles

Truncate before rounding. The truncations approach the regular
part of the original limit. At each fixed cutoff and mesh the
budget splits among the subbundles of one flag.
-/

noncomputable section
open ParabolicBundle RankModule WeightCone BundleFiltration LimitBundleFiltration
  CatZeroCone CatZeroCone.Ultralimit Filter Topology Finset RealFiltration MetricLattice
  JetGeometry
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Layers

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

local notation "W" => Ultrapower M.Filtration
local notation "B" => LimitBundleFiltration W
local notation "U" => (hyperfilter ℕ)
local notation "allB" => (ofConst U (indicator (⊤ : Subbundle M)) : B)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : B)
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) : B)

variable {Ω : LimitBundleFiltration (Ultrapower M.Filtration)} {D : ℝ}

theorem degree_grid {w : ℕ → BundleFiltration M} {R : ℕ} {d : ℕ → ℝ}
    (hw : ∀ k, (w k).HasIntegerJumps R) (lim : Tendsto d U (𝓝 D))
    (ok : ∀ k, (w k).StepsIn (Subbundle.finiteDegree M) ∧
      (w k).quotientDegree / scale W k ≤ d k) :
    ∃ b : ℕ → ℝ, (∀ i ∈ range (2*R),
        (∀ k, (w k).step ((i:ℝ)+1-R) ∈ Subbundle.finiteDegree M) ∧
        Tendsto (fun k => ((w k).step ((i:ℝ)+1-R)).quotientDegree / scale W k)
          U (𝓝 (b i))) ∧
        ∑ i ∈ range (2*R), b i ≤ D := by
  let S (i k : ℕ) := (w k).step ((i:ℝ)+1-R)
  let f (i k : ℕ) : ℝ := (S i k).quotientDegree / scale W k
  have pos (i k : ℕ) : 0 ≤ f i k := div_nonneg
    (Real.iSup_nonneg fun _ => Subbundle.sectionDeficit_nonneg _) (scale W k).coe_nonneg
  have total (k : ℕ) : ∑ i ∈ range (2*R), f i k ≤ d k := by
    unfold f S
    rw [← sum_div,← lovasz_forward (hw k) Subbundle.quotientDegree_bot,
      Subbundle.quotientDegree_top,mul_zero,add_zero]
    exact (ok k).2
  let b i := limUnder U (f i)
  have limit (i : ℕ) (hi : i ∈ range (2*R)) : Tendsto (f i) U (𝓝 (b i)) := by
    suffices bd : ∀ᶠ k in U, ‖f i k‖ ≤ D+1 from (hyperfilter ℕ).tendsto_limUnder_of_norm_le bd
    filter_upwards [lim.eventually_le_const (lt_add_one D)] with k hk
    rw [Real.norm_eq_abs,abs_of_nonneg (pos i k)]
    exact (single_le_sum (f := fun j => f j k) (fun j _ => pos j k) hi).trans ((total k).trans hk)
  exact ⟨b,fun i hi => ⟨fun k => (ok k).1 _,limit i hi⟩,
    le_of_tendsto_of_tendsto' (tendsto_finsetSum _ limit) lim total⟩

theorem degree_indicator (S : ℕ → Subbundle M) (fin : ∀ k, S k ∈ Subbundle.finiteDegree M)
    {d : ℝ} (lim : Tendsto (fun k => (S k).quotientDegree / scale W k) U (𝓝 d)) :
    DegreeLE (X := W) pt(S) d := by
  refine ⟨_,_,rep_indicator S,lim,fun k => ⟨⟨(Rate.binary_jumps _).isFinite,?_⟩,?_⟩⟩
  · intro t
    rw [step_indicator]
    split_ifs
    · exact Subbundle.top_mem_finiteDegree
    · exact fin k
    exact Subbundle.bot_mem
  simp [BundleFiltration.quotientDegree,lovasz_indicator]

theorem round_bundle (h : Ω.DegreeLE D) (r m : ℕ) :
    ∃ (w : ℕ → BundleFiltration M) (z : B), Represents w z ∧
      (∀ k, (w k).HasIntegerJumps (m*r)) ∧ dist ((m:ℝ≥0) • Ω.truncate r) z ≤ 1 ∧
      ∃ b : ℕ → ℝ, (∀ i ∈ range (2*(m*r)),
        (∀ k, (w k).step ((i:ℝ)+1-(↑(m*r:ℕ) : ℝ)) ∈ Subbundle.finiteDegree M) ∧
        Tendsto (fun k => ((w k).step ((i:ℝ)+1-(↑(m*r:ℕ) : ℝ))).quotientDegree / scale W k)
          U (𝓝 (b i))) ∧
        ∑ i ∈ range (2*(m*r)), b i ≤ m*D := by
  obtain ⟨u,d,rep,lim,cost⟩ := h
  let f (k : ℕ) : BundleFiltration M := (m:ℝ≥0) • (u k).truncate r
  have round (k : ℕ) : ∃ v : BundleFiltration M, v.HasIntegerJumps (m*r) ∧
      v.StepsIn (Subbundle.finiteDegree M) ∧ v.quotientDegree ≤ (f k).quotientDegree ∧
      dist (f k) v ≤ 1 := by
    have steps : (f k).HasFiniteDegreeSteps := (cut_steps (cost k).1 _).smul _
    have bd : (f k).IsBounded (↑(m*r:ℕ) : ℝ) := by
      simpa using ((u k).isBounded_truncate r).smul (m:ℝ≥0)
    obtain ⟨v,jumps,ok,cheap,near⟩ := steps.isFinite.exists_hasIntegerJumps_lovasz_le
      bd steps.stepsIn (fun A => (-1:ℝ) * A.quotientDegree)
    rw [lovasz_const_mul,lovasz_const_mul] at cheap
    exact ⟨v,jumps,ok,by simpa [BundleFiltration.quotientDegree] using cheap,
      by simpa [Subbundle.val_top_eq_one] using near⟩
  choose w jumps steps cheap near using round
  obtain ⟨rep',dst⟩ := ((rep.truncate r).smul (m:ℝ≥0)).dist_ofFamily_le (y := w)
    (.of_forall near) (tendsto_const_nhds (x := (1:ℝ)))
  refine ⟨w,_,rep',jumps,dst,degree_grid jumps (lim.const_mul (m:ℝ)) fun k => ⟨steps k,?_⟩⟩
  refine (div_le_div_of_nonneg_right (cheap k) (scale W k).coe_nonneg).trans ?_
  unfold f
  rw [quotientDegree_smul,NNReal.coe_natCast,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (cut_degree (cost k).1 _) (scale W k).coe_nonneg).trans
      (cost k).2) (Nat.cast_nonneg _)

end HeightGeometry.Layers
