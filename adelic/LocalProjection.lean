import BoundedLattice
import New.Foundations.Filtration.FiltrationPairing

/-!
# What every local pairing sees

A limit of filtration pairings factors through the projection
in either argument whenever the other argument is approximable
by bounded jumps. The positive scales can vary arbitrarily.
-/

noncomputable section
open RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {L : Type*} [CompleteMetricLattice L] {μ : ℝ} (P : FiltrationPairing L μ)
  {q : ℕ → ℝ≥0} (pos : ∀ n, 0 < q n)
local notation "V" => Ultrapower (RealFiltration L)
local notation "C(" a ")" => ofConst (hyperfilter ℕ) (RealFiltration.const (L := L) a)
local notation "p" => BusemannPairing.pair (FiltrationPairing.atScales P pos)

theorem scaled_mono {x y : V} (le : x ≤ y) :
    Monotone (fun z => p z y - p z x) := by
  intro a b hab
  obtain ⟨u,v,hu,hv,order⟩ := exists_represents_le le
  obtain ⟨r,s,hr,hs,other⟩ := exists_represents_le hab
  refine le_of_tendsto_of_tendsto'
    ((P.tendsto_atScales pos hr hv).sub (P.tendsto_atScales pos hr hu))
    ((P.tendsto_atScales pos hs hv).sub (P.tendsto_atScales pos hs hu)) fun n => ?_
  rw [← sub_div,← sub_div]
  exact div_le_div_of_nonneg_right
    (P.monotone_sub (smul_le_smul_of_le (q n) (order n)) (other n)) (q n).coe_nonneg

private theorem scaled_left_constant (x : V) (c : ℝ) :
    p C(c) x = c * (μ * x.mean) := by
  refine tendsto_nhds_unique (P.tendsto_atScales pos (.const _) x.represents_out)
    (((x.represents_out.tendsto_mean.const_mul μ).const_mul c).congr fun n => ?_)
  have nz : (q n : ℝ) ≠ 0 := by exact_mod_cast (pos n).ne'
  rw [RealFiltration.const,P.shift_left,P.zero_left,P.pair_indicator_top,mean_smul]
  field_simp
  ring

private theorem scaled_right_constant (x : V) (c : ℝ) :
    p x C(c) = c * (μ * x.mean) := by
  refine tendsto_nhds_unique (P.tendsto_atScales pos x.represents_out (.const _))
    (((x.represents_out.tendsto_mean.const_mul μ).const_mul c).congr fun n => ?_)
  have nz : (q n : ℝ) ≠ 0 := by exact_mod_cast (pos n).ne'
  rw [smul_const,RealFiltration.const,P.shift_right,P.zero_right]
  field_simp
  ring

/-- If one argument is a limit of bounded jumps, the other
argument may be projected without loss in either order. -/
theorem local_pairing_projection (x z : V) (tail : boundedPart z = z) :
    p z x = p z (boundedPart x) ∧ p x z = p (boundedPart x) z := by
  have eq : boundedPart x = boundedPart (boundedPart x) := (boundedPart_fixed x).symm
  refine ⟨boundedPart_probe p (P.atScales pos).continuous_pair (fun h => scaled_mono P pos h)
    ?_ eq tail,boundedPart_probe (fun a b => p b a) ?_ ?_ ?_ eq tail⟩
  · intro c a b h
    rw [scaled_left_constant,scaled_left_constant,h]
  · intro a
    exact (LipschitzWith.of_le_add_mul' (‖a‖ * μ) fun b c => by
      linarith only [(P.atScales pos).pair_sub_pair_le_mul_dist_right a b c]).continuous
  · intro a b le u v huv
    have h := scaled_mono P pos huv le
    dsimp only at h ⊢
    linarith only [h]
  intro c a b h
  rw [scaled_right_constant,scaled_right_constant,h]

end JetGeometry
