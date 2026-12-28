import DegreeBounds
import ParabolicStage

/-!
# The closed epigraph of the parabolic degree

Finite flags with a fixed bound on all jumps recover exactly
the regular part of the domain. The degree bound on that part
is unchanged. Both inclusions use the original section cost.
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
local notation "Γ" => (fun (k : ℕ) (A : Subbundle M) =>
  BundleFiltration.parabolicDegree ν markAt(k) (indicator A) / (scale (Ultrapower M.Filtration) k : ℝ))
local notation "P" => degreeSupport (Subbundle.finiteDegree M) Γ

local notation "D₀" => (Subbundle.finiteDegree M : Set (Subbundle M))
local notation "E" => Degree.witnesses (Subbundle.finiteDegree M) Γ

private theorem parabolic_score (k : ℕ) {x : BundleFiltration M} (fin : x.IsFinite) :
    lovasz (Γ k) x = BundleFiltration.parabolicDegree ν markAt(k) x / scale W k := by
  rw [parabolicDegree_eq_lovasz ν markAt(k) fin]
  simp only [div_eq_inv_mul,lovasz_const_mul]

private theorem mark_limit {y : B} {w : ℕ → BundleFiltration M} (rep : Represents w y) :
    Tendsto (fun k => ∑ i, BundleFiltration.localDegree (ν i) (markAt(k) i)
      (w k) / scale W k) U (𝓝 gain(y)) := by
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  apply tendsto_localDegree_div_scale (ν i) _ rep
  have nz (k : ℕ) := (scale_pos W k).ne'
  simpa only [inv_smul_smul₀ (nz _)] using! (z i).represents_out

private theorem test_fixed {L : Type*} [CompleteMetricLattice L]
    {D : Set L} {w : ℕ → RealFiltration L} {y : Ultrapower (RealFiltration L)}
    (rep : Represents w y) (test : Degree.Test D w) : boundedPart y = y := by
  obtain ⟨r,_,bd⟩ := test.bound
  apply (boundedPart_eq_iff y).mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop r)] with n hn
  have high : y ≤ ofConst U (RealFiltration.const (n:ℝ)) :=
    rep.le (.const _) fun k => ((bd k).mono hn).2
  have low : ofConst U (RealFiltration.const (-(n:ℝ))) ≤ y :=
    (Represents.const _).le rep fun k => ((bd k).mono hn).1
  simp [Ultralimit.truncate,inf_eq_left.mpr high,sup_eq_left.mpr low]

theorem degree_of_test {y : B} {b : ℝ} (h : (y,b) ∈ E) :
    boundedPart y = y ∧ y.DegreeLE (b+gain(y)) := by
  obtain ⟨w,rep,hw,low⟩ := h
  have fin (k : ℕ) : BundleFiltration.HasFiniteDegreeSteps (w k) := ⟨hw.finite k,hw.steps k⟩
  let d (k : ℕ) := BundleFiltration.quotientDegree (w k) / scale W k
  have lim := mark_limit ν z rep
  have cap (ε : ℝ) (pos : 0 < ε) : ∀ᶠ k in U, d k ≤ b+gain(y)+ε := by
    filter_upwards [low _ (half_pos pos),lim.eventually_le_const
      (lt_add_of_pos_right _ (half_pos pos))] with k l h
    rw [parabolic_score ν z k (hw.finite k),BundleFiltration.parabolicDegree,
      sub_div,sum_div] at l
    unfold d
    linarith only [l,h]
  have bd : ∀ᶠ k in U, ‖d k‖ ≤ b+gain(y)+1 := by
    filter_upwards [cap 1 one_pos] with k hk
    rwa [Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ d k from div_nonneg (quotientDegree_nonneg _) (scale W k).coe_nonneg)]
  have t := (hyperfilter ℕ).tendsto_limUnder_of_norm_le bd
  have le : limUnder U d ≤ b+gain(y) :=
    le_of_forall_pos_le_add fun ε pos => le_of_tendsto t (cap ε pos)
  exact ⟨test_fixed rep hw, DegreeLE.mono ⟨w,d,rep,t,fun k => ⟨fin k,le_rfl⟩⟩ le⟩

theorem test_of_degree {y : B} {d : ℝ} (h : y.DegreeLE d) (R : ℕ) :
    (y.truncate R,d - gain(y.truncate R)) ∈ E := by
  obtain ⟨w,c,rep,lim,ok⟩ := h
  let v (k : ℕ) : BundleFiltration M := (w k).truncate R
  have fin (k : ℕ) : (v k).HasFiniteDegreeSteps := cut_steps (ok k).1 _
  have test : Degree.Test D₀ v :=
    ⟨⟨R,by positivity,fun k => by simpa using (w k).isBounded_truncate R⟩,
      fun k => (fin k).isFinite,fun k => (fin k).stepsIn⟩
  have tr : Represents v (y.truncate R) := rep.truncate R
  refine ⟨v,tr,test,fun ε pos => ?_⟩
  filter_upwards [((mark_limit ν z tr).sub lim).eventually_const_le
    (sub_lt_self _ pos)] with k high
  have bd := (div_le_div_of_nonneg_right (cut_degree (ok k).1 R)
    (scale W k).coe_nonneg).trans (ok k).2
  rw [parabolic_score ν z k (fin k).isFinite,BundleFiltration.parabolicDegree,sub_div,sum_div]
  unfold v at high ⊢
  linarith only [bd,high]

private theorem graph_closure {Y : Type*} [TopologicalSpace Y] {S : Set (Y × ℝ)}
    (reg : Y → Prop) (Q : Y → ℝ → Prop) (f : Y → ℝ)
    (left : IsClosed {y | reg y}) (right : IsClosed {p : Y × ℝ | Q p.1 p.2})
    (cont : Continuous f)
    (test : ∀ y b, (y,b) ∈ S → reg y ∧ Q y (b+f y))
    (cut : ∀ y d, reg y → Q y d → ∃ u : ℕ → Y, Tendsto u atTop (𝓝 y) ∧
      ∀ n, (u n,d-f (u n)) ∈ S) (y : Y) (b : ℝ) :
    (y,b) ∈ closure S ↔ reg y ∧ Q y (b+f y) := by
  have ct : Continuous (fun p : Y × ℝ => (p.1,p.2+f p.1)) := by fun_prop
  have cl : IsClosed {p : Y × ℝ | reg p.1 ∧ Q p.1 (p.2+f p.1)} :=
    (left.preimage continuous_fst).inter (right.preimage ct)
  constructor
  · intro h
    exact closure_minimal (s := S) (fun p => test p.1 p.2) cl h
  rintro ⟨regular,le⟩
  obtain ⟨u,t,ok⟩ := cut y _ regular le
  have cf : Continuous (fun p : Y => (p,b+f y-f p)) := by fun_prop
  have inside : (y,b+f y-f y) ∈ closure S := by
    apply isClosed_closure.mem_of_tendsto ((cf.tendsto y).comp t)
    exact .of_forall fun n => subset_closure (ok n)
  rwa [add_sub_cancel_right] at inside

theorem parabolic_epigraph (y : B) (b : ℝ) :
    (y,b) ∈ closure E ↔ boundedPart y = y ∧ y.DegreeLE (b+gain(y)) := by
  refine graph_closure (Y := B) (S := E) (fun p => boundedPart p = p) DegreeLE
    (fun p => gain(p)) (isClosed_eq continuous_boundedPart continuous_id)
    (isClosed_degreeLE W) (by fun_prop) (fun _ _ => degree_of_test ν z) ?_ y b
  intro p d reg le
  exact ⟨_,(boundedPart_eq_iff p).mp reg,test_of_degree ν z le⟩

end HeightGeometry.Layers
