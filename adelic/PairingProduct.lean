import LocalProjection
import FlagProduct

/-!
# Every local pairing separates the two coordinates

For two ordered flags of equal mean, the difference between
their responses is unchanged by a finite shift of the probe.
Monotonicity puts its value at each approximation of the
singular part between those same two values.
-/

noncomputable section
open RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry
variable {L : Type*} [CompleteMetricLattice L]
local notation "V" => Ultrapower (RealFiltration L)

private theorem diff_at_singular (f : V → V → ℝ) (cont : ∀ z, Continuous (f · z))
    (mono : ∀ {u v : V}, u ≤ v → Monotone (fun z => f z v - f z u))
    (slide : ∀ (z : V) (c : ℝ) (u v : V), u.mean = v.mean →
      f (z.shift c) v - f (z.shift c) u = f z v - f z u)
    (z : V) {x y : V} (eq : boundedPart x = boundedPart y) :
    f (singularPart z) x - f (singularPart z) y = f z x - f z y := by
  obtain ⟨w,lim,b⟩ := singularPart_approximation z
  have ordered {u v : V} (le : u ≤ v) (m : u.mean = v.mean) :
      f (singularPart z) v - f (singularPart z) u = f z v - f z u := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((((cont v).sub (cont u)).tendsto _).comp lim) tendsto_const_nhds
      (Eventually.of_forall fun n => ?_)
    exact ((mono le (b n).2).trans_eq (slide z n u v m)).antisymm
      ((slide z (-n) u v m).symm.trans_le (mono le (b n).1))
  have a : (x ⊓ y).mean = x.mean := by
    rw [← mean_boundedPart (x ⊓ y),boundedPart_inf,eq,inf_idem,← eq,mean_boundedPart]
  have b : (x ⊓ y).mean = y.mean := by
    rw [← mean_boundedPart (x ⊓ y),boundedPart_inf,eq,inf_idem,mean_boundedPart]
  linarith only [ordered inf_le_left a,ordered inf_le_right b]

variable {μ : ℝ} (P : FiltrationPairing L μ) {q : ℕ → ℝ≥0} (pos : ∀ n, 0 < q n)
local notation "p" => BusemannPairing.pair (FiltrationPairing.atScales P pos)

private theorem slide_left (x y : V) (c : ℝ) :
    p (x.shift c) y = p x y + c * (μ * y.mean) := by
  refine tendsto_nhds_unique (P.tendsto_atScales pos (x.represents_out.shift c) y.represents_out)
    (((P.tendsto_atScales pos x.represents_out y.represents_out).add
      ((y.represents_out.tendsto_mean.const_mul μ).const_mul c)).congr fun n => ?_)
  have nz : (q n : ℝ) ≠ 0 := by exact_mod_cast (pos n).ne'
  rw [P.shift_left,P.pair_indicator_top,mean_smul]
  field_simp

private theorem slide_right (x y : V) (c : ℝ) :
    p x (y.shift c) = p x y + c * (μ * x.mean) := by
  refine tendsto_nhds_unique (P.tendsto_atScales pos x.represents_out (y.represents_out.shift c))
    (((P.tendsto_atScales pos x.represents_out y.represents_out).add
      ((x.represents_out.tendsto_mean.const_mul μ).const_mul c)).congr fun n => ?_)
  have nz : (q n : ℝ) ≠ 0 := by exact_mod_cast (pos n).ne'
  rw [smul_shift,P.shift_right]
  field_simp

/-- Only monotonicity of increments and shifts enter the separation. -/
theorem pairing_product (Q : BusemannPairing V μ)
    (inc : ∀ {u v : V}, u ≤ v → Monotone (fun z => Q.pair z v - Q.pair z u))
    (sl : ∀ (u v : V) (c : ℝ), Q.pair (u.shift c) v = Q.pair u v + c * (μ * v.mean))
    (sr : ∀ (u v : V) (c : ℝ), Q.pair u (v.shift c) = Q.pair u v + c * (μ * u.mean))
    (x y : V) : Q.pair x y =
      Q.pair (boundedPart x) (boundedPart y) + Q.pair (singularPart x) (singularPart y) := by
  have left := diff_at_singular Q.pair Q.continuous_pair (fun le => inc le)
    (fun z c u v h => by rw [sl,sl,h,add_sub_add_right_eq_sub]) x
    (boundedPart_fixed y).symm
  have c (a : V) : Continuous (Q.pair a ·) :=
    (LipschitzWith.of_le_add_mul' (‖a‖ * μ) fun b d => by
      linarith only [Q.pair_sub_pair_le_mul_dist_right a b d]).continuous
  have mono {u v : V} (le : u ≤ v) : Monotone (fun z => Q.pair v z - Q.pair u z) := by
    intro a b h
    have eq := inc h le
    dsimp only at eq ⊢
    linarith only [eq]
  have right := diff_at_singular (fun z t => Q.pair t z) c (fun le => mono le)
    (fun z r u v h => by rw [sr,sr,h,add_sub_add_right_eq_sub]) y
    ((boundedPart_singularPart x).trans boundedPart_zero.symm)
  rw [BusemannPairing.zero_left,BusemannPairing.zero_left,sub_zero,sub_zero] at right
  have project (w : V) : Q.pair w (boundedPart y) = Q.pair (boundedPart w) (boundedPart y) := by
    refine boundedPart_probe (fun a b => Q.pair b a) c (fun le => mono le) ?_
      (boundedPart_fixed w).symm (boundedPart_fixed y)
    intro a u v eq
    have same : (0 : V).shift a = ofConst (hyperfilter ℕ) (const a) :=
      (Represents.zero.shift a).unique (.const _) (fun _ => rfl)
    rw [← same,sr,sr,Q.zero_right,Q.zero_right,eq]
  have edge := project (singularPart x)
  rw [boundedPart_singularPart,BusemannPairing.zero_left] at edge
  rw [edge,sub_zero,project x] at left
  rw [right,left]
  ring

/-- The two arguments may both have nonzero singular parts. -/
theorem local_pairing_product (x y : V) :
    p x y = p (boundedPart x) (boundedPart y) + p (singularPart x) (singularPart y) :=
  pairing_product (P.atScales pos) (fun le => scaled_mono P pos le)
    (slide_left P pos) (slide_right P pos) x y

end JetGeometry
