import LocalProjection
import SampleRate

/-!
# Projection of a bundle filtration

Projection commutes with evaluation, including at a moving
point. It preserves every local test whose weight is a limit
of bounded jumps and cannot increase the quotient degree.
-/

noncomputable section
open ParabolicBundle RankModule LimitBundleFiltration WeightCone BundleFiltration
  CatZeroCone CatZeroCone.Ultralimit Filter Topology MetricLatticeHom
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

theorem boundedPart_map {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
    (f : MetricLatticeHom L L') (x : Ultrapower (RealFiltration L)) :
    boundedPart (f.mapUltralimit x) = f.mapUltralimit (boundedPart x) := by
  have cont : Continuous f.mapUltralimit :=
    (LipschitzWith.mk_one f.isNormPreservingContraction_mapUltralimit.dist_le).continuous
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_boundedPart _)
    ((cont.tendsto _).comp (tendsto_boundedPart x)) (Eventually.of_forall fun n => ?_)
  refine ((f.represents_mapUltralimit x.represents_out).truncate n).unique
    (f.represents_mapUltralimit (x.represents_out.truncate n)) fun k =>
      RealFiltration.ext fun a => ?_
  simp only [RealFiltration.step_truncate,RealFiltration.step_map]
  split_ifs
  exacts [f.map_top'.symm,rfl,f.map_bot'.symm]

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {X : Type*} [CatZeroCone X] [WeightCone K M X] {D : ℝ}

theorem boundedPart_degree {Ω : LimitBundleFiltration X} (deg : Ω.DegreeLE D) :
    DegreeLE (X := X) (boundedPart Ω) D := by
  obtain ⟨x,b,hx,lim,all⟩ := deg
  refine (isClosed_degreeLE X).mem_of_tendsto
    ((tendsto_boundedPart Ω).prodMk_nhds tendsto_const_nhds) (Eventually.of_forall fun n =>
      ⟨_,b,hx.truncate n,lim,fun k => ⟨cut_steps (all k).1 n,?_⟩⟩)
  exact (div_le_div_of_nonneg_right (cut_degree (all k).1 n) (scale X k).coe_nonneg).trans
    (all k).2

local notation "W" => Ultrapower M.Filtration
local notation "B" => LimitBundleFiltration W

theorem boundedPart_moving (Ω : B) (s : ℕ → OnePoint K) :
    boundedPart (movingFibre s Ω) = movingFibre s (boundedPart Ω) := by
  have cont : Continuous (movingFibre (M := M) s) :=
    (LipschitzWith.mk_one (moving_contraction s).dist_le).continuous
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_boundedPart _)
    ((cont.tendsto _).comp (tendsto_boundedPart Ω)) (Eventually.of_forall fun n => ?_)
  exact ((moving_rep Ω.represents_out s).truncate n).unique
    (moving_rep (Ω.represents_out.truncate n) s) fun k => (cut_fibre (Ω.out k) (s k) n).symm

theorem boundedPart_fibre (Ω : B) (s : OnePoint K) :
    boundedPart (Ω.fibre s) = LimitBundleFiltration.fibre (X := W) (boundedPart Ω) s := by
  simpa only [moving_constant] using boundedPart_moving Ω (fun _ => s)

theorem boundedPart_const (z : W) :
    boundedPart (const z) = const (boundedPart z) :=
  boundedPart_map (Subbundle.const M) z

/-- A local degree at any point is unchanged if its test weight
is approximable by bounded jumps and its input is projected. -/
theorem local_degree_projection (Ω : B) (s : OnePoint K) {z : W} (fix : boundedPart z = z) :
    localParabolicDegree s z Ω = localParabolicDegree s z (boundedPart Ω) := by
  have same : boundedPart (const z) = const z := by rw [boundedPart_const,fix]
  unfold localParabolicDegree
  exact (local_pairing_projection (localPairing s) (scale_pos W) Ω (const z) same).2

/-- Conversely, for a projected object the test weight may
always be projected. -/
theorem local_weight_projection {Ω : B} (fix : boundedPart Ω = Ω) (s : OnePoint K) (z : W) :
    localParabolicDegree s z Ω = localParabolicDegree s (boundedPart z) Ω := by
  have eq := (local_pairing_projection (localPairing s) (scale_pos W) (const z) Ω fix).1
  rw [boundedPart_const] at eq
  unfold localParabolicDegree
  exact eq

/-- If the weights can all be approximated by bounded jumps,
so can their Harder–Narasimhan filtration. -/
theorem fixed_hn {I : Type} [Fintype I] (ν : I ↪ OnePoint K) {z : I → W}
    (fix : ∀ i, boundedPart (z i) = z i) :
    boundedPart (hnFiltration ν z) = hnFiltration ν z := by
  let H := hnFiltration ν z
  have G : IsGradientOn {x : B | x.HasFiniteDegree} (parabolicDegree ν z) H :=
    isGradientOn_hnFiltration ν z
  have finite : H.HasFiniteDegree := G.mem
  have deg := boundedPart_degree finite.degreeLE
  have up := parabolicDegree_le_inner_hnFiltration ν z (degreeLE_iff.mp deg).1
  have law : parabolicDegree ν z H ≤ parabolicDegree ν z (boundedPart H) := by
    unfold ParabolicBundle.parabolicDegree
    refine sub_le_sub (Finset.sum_le_sum fun i _ => (local_degree_projection H _ (fix i)).le)
      deg.degree_le
  have lower : ‖H‖^2 ≤ ⟪boundedPart H,H⟫ := G.norm_sq_le.trans (law.trans up)
  have pair := boundedPart_pairing H _ (boundedPart_fixed H)
  rw [inner_self] at pair
  apply dist_eq_zero.mp
  nlinarith only [lower,pair,dist_sq_eq (boundedPart H) H]

end JetGeometry
