import UniformSupport

/-!
# A uniform test with the original parabolic degree

One inequality at each stage ranges over all subbundles of finite
degree. Only the rank, the global degree and the prescribed local
terms on single subbundles enter the test.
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

variable {I : Type} [Fintype I] (ν : I ↪ OnePoint K) (z : I → Ultrapower M.Filtration)

local notation "gain(" p ")" => (∑ i, localParabolicDegree (ν i) (z i) (p))
local notation "markAt(" k ")" =>
  (fun i => scale (Ultrapower M.Filtration) k • Ultralimit.out (z i) k)

theorem uniform_parabolic (p : B) :
    (∀ (S : ℕ → Subbundle M) (d : ℝ), (∀ k, S k ∈ Subbundle.finiteDegree M) →
      Tendsto (fun k => (S k).quotientDegree / scale W k) U (𝓝 d) →
      gain(pt(S)) - d ≤ ⟪pt(S),p⟫) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, ∀ A ∈ Subbundle.finiteDegree M,
      BundleFiltration.parabolicDegree ν markAt(k) (indicator A) / scale W k ≤
        ⟪indicator A,p.out k⟫ + ε := by
  let cost (k : ℕ) (A : Subbundle M) := A.quotientDegree / scale W k
  let score (k : ℕ) (A : Subbundle M) :=
    (∑ i, BundleFiltration.localDegree (ν i) (markAt(k) i) (indicator A) / scale W k) -
      ⟪indicator A,p.out k⟫
  let limit (S : ℕ → Subbundle M) := gain(pt(S)) - ⟪pt(S),p⟫
  have trace (S : ℕ → Subbundle M) :
      Tendsto (fun k => score k (S k)) U (𝓝 (limit S)) := by
    refine Tendsto.sub (tendsto_finsetSum _ (fun i _ => ?_))
      ((rep_indicator S).tendsto_inner p.represents_out)
    apply tendsto_localDegree_div_scale (ν i) _ (rep_indicator S)
    have nz (k : ℕ) := (scale_pos W k).ne'
    simpa only [inv_smul_smul₀ (nz _)] using! (z i).represents_out
  have pos (k : ℕ) (A : Subbundle M) : 0 ≤ cost k A := div_nonneg
    (Real.iSup_nonneg fun _ => Subbundle.sectionDeficit_nonneg _) (scale W k).coe_nonneg
  have raw := uniform_support (fun A => A ∈ Subbundle.finiteDegree M)
    ⟨⊥,Subbundle.bot_mem⟩ cost score limit trace ⟨0,by simpa using pos⟩
  have right (k : ℕ) (A : Subbundle M) (ε : ℝ) :
      BundleFiltration.parabolicDegree ν markAt(k) (indicator A) / scale W k ≤
        ⟪indicator A,p.out k⟫ + ε ↔ score k A ≤ cost k A + ε := by
    unfold score cost
    rw [parabolicDegree_indicator,sub_div,sum_div]
    constructor <;> intro h <;> linarith only [h]
  simp_rw [right]
  rw [← raw]
  constructor
  · intro single S c b lim h
    have bd : ∀ᶠ k in U, ‖cost k (S k)‖ ≤ b+1 := by
      filter_upwards [lim.eventually_le_const (lt_add_one b)] with k hk
      rw [Real.norm_eq_abs,abs_of_nonneg (pos _ _)]
      exact (h k).2.trans hk
    have t := (hyperfilter ℕ).tendsto_limUnder_of_norm_le bd
    exact (sub_le_comm.mp (single S _ (fun k => (h k).1) t)).trans
      (le_of_tendsto_of_tendsto' t lim fun k => (h k).2)
  intro all S d fin lim
  exact sub_le_comm.mp (all S _ d lim fun k => ⟨fin k,le_rfl⟩)

end HeightGeometry.Layers
