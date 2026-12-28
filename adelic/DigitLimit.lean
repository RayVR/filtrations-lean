import DigitSeries
import CenteredHeight

/-!
# A single point with many prescribed contact bounds

Start at a centered point of finite support orthogonal to
the residue. The period lengths of the sequence can be
chosen independently of the geometric bound on its steps.
Every finite lower bound passes to the limit. Adding
the low digit gives the same point for all sequences
of lengths.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry EntropyCone Function LatticeBox DigitProfile
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)

theorem period_limit (v : V) {R : (SampleSpace → Unit → ZMod (v.p ^ 1))} (hr : Uniform R)
    {z : X} [IsCentered z] (hz : IsFinitelySupported z) (orth : ⟪info X R,z⟫ = 0)
    {r : ℕ → ℝ≥0} (small : ∀ i, r i ≤ 1) {C : ℝ}
    (decay : ∀ i, (r i : ℝ) * Real.sqrt (Real.log v.p) ≤ C * (1 / 2 : ℝ) ^ i) :
    ∃ u : X, IsCentered u ∧ (HeightLE z 0 → HeightLE u 0) ∧ dist z u ≤ 2 * C ∧
      ∀ A : ℕ → ℝ, (∀ i, 0 < A i) →
        ∃ w : X, IsCentered w ∧ ⟪info X R,w⟫ = 0 ∧ dist z w ≤ 2 * C ∧
          w ∔ info X R = u ∔ info X R ∧
          ∀ i, ∀ t : ℝ≥0, (t:ℝ) ≤ A i →
            v.normalizedLogNorm * ((r i : ℝ) * Real.log v.p) * t ≤
              contact v w (info X R) t := by
  have converge (f : ℕ → X) (start : f 0 = z) (valid : ∀ i, IsCentered (f i))
      (gap : ∀ i, dist (f i) (f (i+1)) = (r i : ℝ) * Real.sqrt (Real.log v.p)) :
      ∃ w : X, Tendsto f atTop (𝓝 w) ∧ IsCentered w ∧ dist z w ≤ 2 * C := by
    have half : (1 / 2 : ℝ) < 1 := by norm_num
    have step (i : ℕ) : dist (f i) (f (i+1)) ≤ C * (1 / 2 : ℝ) ^ i :=
      (gap i).trans_le (decay i)
    obtain ⟨w,lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ C half step)
    refine ⟨w,lim,⟨isClosed_closure.mem_of_tendsto lim ?_⟩,?_⟩
    · exact .of_forall fun i => (valid i).mem
    have near := dist_le_of_le_geometric_of_tendsto _ C half step lim 0
    rw [start,pow_zero] at near
    exact near.trans_eq (by ring)
  obtain ⟨I,T,mono,dep,fresh⟩ := high_digits hr hz
  obtain ⟨g,init,good,steps,sums⟩ := high_sequence v mono dep fresh r
  obtain ⟨u,gu,cu,du⟩ := converge g init (fun i => (good i).1) steps
  refine ⟨u,cu,fun free => (closed_zero X).mem_of_tendsto gu
    (.of_forall fun i => (good i).2 free),du,?_⟩
  intro A pos
  obtain ⟨f,start,eq,valid,gap,_,bound⟩ :=
    period_sequence v hr mono dep fresh orth small init sums pos
  obtain ⟨w,lim,cw,dw⟩ := converge f start (fun i => (valid i).1) gap
  have ci : Continuous (fun u : X => ⟪info X R,u⟫) := by fun_prop
  have closed := isClosed_eq ci (continuous_const (y := (0:ℝ)))
  have zero : ⟪info X R,w⟫ = 0 :=
    closed.mem_of_tendsto lim (.of_forall fun i => (valid i).2.2)
  refine ⟨w,cw,zero,dw,?_,?_⟩
  · have add : Continuous fun y : X => y ∔ info X R := by fun_prop
    have left := add.continuousAt.tendsto.comp lim
    have right := add.continuousAt.tendsto.comp gu
    exact tendsto_nhds_unique (left.congr eq) right
  intro i t le
  have inner : Continuous (fun u : X => ⟪u,t • info X R⟫) := by fun_prop
  have cont : Continuous (fun u : X => contact v u (info X R) t) :=
    continuous_const.mul ((v.pairing.continuous_pair (t • info X R)).sub inner)
  exact ge_of_tendsto (cont.continuousAt.tendsto.comp lim)
    ((eventually_gt_atTop i).mono fun j gt => bound i j gt t le)

/-- An arbitrarily slow sequence of slopes covers the entire tail
if the interval for each slope extends past the next threshold. -/
theorem cover_sublinear {b : ℝ≥0 → ℝ}
    (slow : Tendsto (fun t : ℝ≥0 => b t / (t:ℝ)) atTop (𝓝 0))
    {c : ℕ → ℝ} (positive : ∀ i, 0 < c i) :
    ∃ A : ℕ → ℝ, (∀ i, 0 < A i) ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∃ i, (t:ℝ) ≤ A i ∧ b t < c i * t := by
  choose B good using fun i => Filter.eventually_atTop.mp (slow.eventually_lt_const (positive i))
  let A (i : ℕ) : ℝ := max ((i:ℝ) + 1) (B (i+1))
  refine ⟨A,fun i => lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop (B 0),eventually_gt_atTop 0] with t start ht
  have covering : ∃ i, (t:ℝ) ≤ A i := by
    obtain ⟨i,lt⟩ := exists_nat_gt (t:ℝ)
    exact ⟨i,(lt.le.trans (le_add_of_nonneg_right zero_le_one)).trans (le_max_left ..)⟩
  refine ⟨Nat.find covering,Nat.find_spec covering,?_⟩
  suffices h : B (Nat.find covering) ≤ t from
    (div_lt_iff₀ (NNReal.coe_pos.mpr ht)).mp (good _ t h)
  cases e : Nat.find covering with
  | zero => exact start
  | succ j =>
    have lower := lt_of_not_ge (Nat.find_min covering (show j < Nat.find covering by omega))
    exact NNReal.coe_le_coe.mp ((le_max_right ..).trans lower.le)

end JetGeometry
