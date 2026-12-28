import BundleSupport

/-!
# A minimum norm characterization by single subbundles

The feasible set uses one mean and one inequality per moving
subbundle of finite degree. The unique point of least norm is the
regular part of the marked Harder–Narasimhan filtration. This
identification also gives a bound on the error of a feasible point.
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

theorem full_indicator {L : Type*} [CompleteMetricLattice L] :
    indicator (⊤ : L) = RealFiltration.const 1 := by
  ext t
  rw [step_indicator,step_const]
  split_ifs <;> first | rfl | linarith

theorem local_top (s : OnePoint K) (y : W) :
    localParabolicDegree s y allB = y.mean := by
  let h : W := ofConst U (RealFiltration.const 1)
  have e : allB = LimitBundleFiltration.const h := by
    rw [full_indicator]
    refine (Represents.const _).unique
      ((Subbundle.const M).represents_mapUltralimit
        (Represents.const (𝒰 := U) (RealFiltration.const 1))) fun k => ?_
    ext t
    simp only [step_map,step_const]
    split_ifs
    exacts [(Subbundle.const M).map_top'.symm,(Subbundle.const M).map_bot'.symm]
  rw [e,localParabolicDegree_const]
  rfl

theorem subbundle_feasible :
    let H := boundedPart (hnFiltration ν z)
    H.mean = ∑ i, (z i).mean ∧
      ∀ (S : ℕ → Subbundle M) (d : ℝ), (∀ k, S k ∈ Subbundle.finiteDegree M) →
      Tendsto (fun k => (S k).quotientDegree / scale W k) U (𝓝 d) →
        gain(pt(S)) - d ≤ ⟪pt(S),H⟫ := by
  refine ⟨by rw [mean_boundedPart,hn_mean],fun S d fin lim => ?_⟩
  have hd := degree_indicator S fin lim
  rw [← boundedPart_pairing _ _ (projected_indicator S)]
  exact (sub_le_sub_left hd.degree_le _).trans
    (parabolicDegree_le_inner_hnFiltration ν z (degreeLE_iff.mp hd).1)

theorem subbundle_bound {p : B} (mass : p.mean = ∑ i, (z i).mean)
    (single : ∀ (S : ℕ → Subbundle M) (d : ℝ), (∀ k, S k ∈ Subbundle.finiteDegree M) →
      Tendsto (fun k => (S k).quotientDegree / scale W k) U (𝓝 d) →
      gain(pt(S)) - d ≤ ⟪pt(S),p⟫) {Ω : B} (regular : boundedPart Ω = Ω)
    (fin : Ω.HasFiniteDegree) : ParabolicBundle.parabolicDegree ν z Ω ≤ ⟪Ω,p⟫ := by
  let T (y : B) := gain(y) - ⟪y,p⟫
  have cont : Continuous T := by unfold T; fun_prop
  have hom (s : ℝ≥0) (y : B) : T (s • y) = s*T y := by
    simp only [T,localParabolicDegree_smul_right,CatZeroCone.inner_smul_left,mul_sub,mul_sum]
  have layers {N : ℕ} {v : ℕ → BundleFiltration M} {y : B} (rep : Represents v y)
      (hw : ∀ k, (v k).HasIntegerJumps N) :
      T y + N*T allB = ∑ j ∈ range (2*N), T level(v,N,j) := by
    unfold T
    rw [sum_sub_distrib,← inner_layers rep hw p,sum_comm (s := range (2*N))]
    simp_rw [← local_degree_layers rep hw]
    rw [sum_add_distrib,← Finset.mul_sum]
    ring
  have top : T allB = 0 := by
    unfold T
    simp_rw [local_top]
    rw [CatZeroCone.inner_comm,full_indicator,← mass]
    exact sub_self _
  have bound := (regular_support cont hom layers top).mp (fun S d fin lim =>
    sub_le_comm.mp (single S d fin lim)) Ω _ fin.degreeLE
  rw [regular] at bound
  exact sub_le_comm.mp bound

theorem subbundle_minimum {p : B} (mass : p.mean = ∑ i, (z i).mean)
    (single : ∀ (S : ℕ → Subbundle M) (d : ℝ), (∀ k, S k ∈ Subbundle.finiteDegree M) →
      Tendsto (fun k => (S k).quotientDegree / scale W k) U (𝓝 d) →
      gain(pt(S)) - d ≤ ⟪pt(S),p⟫) :
    let H := boundedPart (hnFiltration ν z)
    ‖H‖^2 + dist H p ^ 2 ≤ ‖p‖^2 := by
  rw [boundedPart_hn]
  let h := hnFiltration ν (fun i => boundedPart (z i))
  have g := isGradientOn_hnFiltration ν (fun i => boundedPart (z i))
  have fix : boundedPart h = h := fixed_hn ν fun _ => boundedPart_fixed _
  have bound := subbundle_bound ν z mass single fix g.mem
  unfold ParabolicBundle.parabolicDegree at bound
  have eq : gain(h) = ∑ i, localParabolicDegree (ν i) (boundedPart (z i)) h :=
    sum_congr rfl fun _ _ => local_weight_projection fix _ _
  rw [eq] at bound
  have le : ‖h‖^2 ≤ ⟪h,p⟫ := g.norm_sq_le.trans bound
  change ‖h‖^2 + dist h p ^ 2 ≤ ‖p‖^2
  rw [dist_sq_eq]
  linarith

end HeightGeometry.Layers
