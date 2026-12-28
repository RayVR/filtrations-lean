import FiniteInterpolation
import MovingEvaluation
import Lib.ValuedLattice.RealFiltration.LimitLattice

/-!
# The rate at which the number of observations must increase

Compare the total degree before normalization with the number
of observed points. If the quotient tends to zero, a single
moving point detects at least the distance at every fixed
truncation level.
-/

noncomputable section
open ParabolicBundle RankModule LimitBundleFiltration WeightCone BundleFiltration
  CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal
namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {T : ℕ → Finset (OnePoint K)} {Ω Ψ : Ultrapower (BundleFiltration M)}
  {x y : ℕ → BundleFiltration M}

private theorem sample_cap (x y : BundleFiltration M) (hx : x.HasFiniteDegreeSteps)
    (hy : y.HasFiniteDegreeSteps) {S : Finset (OnePoint K)} (nonempty : S.Nonempty)
    {a : OnePoint K} (high : ∀ t ∈ S, dist (x.map (Subbundle.fibre t)) (y.map (Subbundle.fibre t)) ≤
      dist (x.map (Subbundle.fibre a)) (y.map (Subbundle.fibre a)))
    {u v q : ℝ} (pos : 0 < q) (dx : x.quotientDegree / q ≤ u) (dy : y.quotientDegree / q ≤ v)
    (R : ℝ≥0) :
    dist (x.truncate R) (y.truncate R) ^ 2 -
      dist (x.map (Subbundle.fibre a)) (y.map (Subbundle.fibre a)) ^ 2 ≤
        4 * R * ((u + v) / (S.card / q)) := by
  let l := dist (x.map (Subbundle.fibre a)) (y.map (Subbundle.fibre a))
  let d := dist (x.truncate R) (y.truncate R)
  have h : (S.card:ℝ) * (d ^ 2 - l ^ 2) ≤ 4 * R * (u * q + v * q) :=
    sample_distance (cut_steps hx R) (cut_steps hy R) (x.isBounded_truncate R)
      (y.isBounded_truncate R) ((cut_degree hx R).trans ((div_le_iff₀ pos).mp dx))
      ((cut_degree hy R).trans ((div_le_iff₀ pos).mp dy)) (fun s hs => by
        rw [cut_fibre,cut_fibre]
        exact (cut_short ..).trans (high s hs))
  have card : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr nonempty
  change d^2 - l^2 ≤ _
  rw [← mul_div_assoc,le_div_iff₀ (div_pos card pos),← mul_div_assoc,div_le_iff₀ pos]
  linarith only [h]

/-- A moving point that maximizes each finite distance detects
the global distance of every truncation simultaneously. -/
theorem sampled_truncations (rx : Represents x Ω) (ry : Represents y Ψ)
    {u v q : ℕ → ℝ} (pos : ∀ n, 0 < q n)
    (left : ∀ n, (x n).HasFiniteDegreeSteps ∧ (x n).quotientDegree / q n ≤ u n)
    (right : ∀ n, (y n).HasFiniteDegreeSteps ∧ (y n).quotientDegree / q n ≤ v n)
    (active : ∀ᶠ n in hyperfilter ℕ, (T n).Nonempty)
    (rate : Tendsto (fun n => (u n + v n) / ((T n).card / q n)) (hyperfilter ℕ) (𝓝 0)) :
    ∃ s : ℕ → OnePoint K, (∀ᶠ n in hyperfilter ℕ, s n ∈ T n) ∧
      ∀ R : ℝ≥0, dist (Ω.truncate R) (Ψ.truncate R) ≤
        dist (movingFibre s Ω) (movingFibre s Ψ) := by
  let f := fun n a =>
    dist ((x n).map (Subbundle.fibre a)) ((y n).map (Subbundle.fibre a))
  have pick (n) : ∃ a, (T n).Nonempty → a ∈ T n ∧ ∀ t ∈ T n, f n t ≤ f n a := by
    by_cases h : (T n).Nonempty
    · obtain ⟨a,mem,high⟩ := Finset.exists_max_image (T n) (f n) h
      exact ⟨a,fun _ => ⟨mem,high⟩⟩
    exact ⟨OnePoint.infty,fun hn => (h hn).elim⟩
  choose s high using pick
  refine ⟨s,active.mono (fun n hn => (high n hn).1),fun R => ?_⟩
  have a := ((rx.truncate R).tendsto_dist (ry.truncate R)).pow 2
  have b := ((moving_rep rx s).tendsto_dist (moving_rep ry s)).pow 2
  have zero := rate.const_mul (4 * (R:ℝ))
  rw [mul_zero] at zero
  refine le_of_sq_le_sq (sub_nonpos.mp (le_of_tendsto_of_tendsto (a.sub b) zero ?_)) dist_nonneg
  filter_upwards [active] with n hn
  exact sample_cap _ _ (left n).1 (right n).1 hn (high n hn).2 (pos n)
    (left n).2 (right n).2 R

/-- The entire tail function can be read at any moving point. -/
theorem moving_tail (Ω : Ultrapower (BundleFiltration M)) (s : ℕ → OnePoint K) (R : ℝ≥0) :
    dist Ω (Ω.truncate R) = dist (movingFibre s Ω) ((movingFibre s Ω).truncate R) :=
  tendsto_nhds_unique (Ω.represents_out.tendsto_dist (Ω.represents_out.truncate R))
    (((moving_rep Ω.represents_out s).tendsto_dist ((moving_rep Ω.represents_out s).truncate R)).congr
      fun n => (fibre_tail (Ω.out n) (s n) R).symm)

/-- When the selected value agrees, it suffices that the
truncations converge for one of the two objects. -/
theorem eq_of_sampled_truncations (tail : Tendsto (fun n : ℕ => Ω.truncate n) atTop (𝓝 Ω))
    {s : ℕ → OnePoint K} (eq : movingFibre s Ω = movingFibre s Ψ)
    (high : ∀ R : ℝ≥0, dist (Ω.truncate R) (Ψ.truncate R) ≤
      dist (movingFibre s Ω) (movingFibre s Ψ)) : Ω = Ψ := by
  have bound (n : ℕ) : dist Ω Ψ ≤ 2 * dist Ω (Ω.truncate n) := by
    have caps := high n
    rw [eq,dist_self] at caps
    have same : dist Ω (Ω.truncate n) = dist Ψ (Ψ.truncate n) := by
      rw [moving_tail Ω s,eq,← moving_tail Ψ s]
    have triangle := dist_triangle_right Ω Ψ (Ω.truncate n)
    rw [dist_le_zero.mp caps] at triangle same ⊢
    linarith only [triangle,same]
  have lim := (tendsto_const_nhds (x := Ω) |>.dist tail).const_mul 2
  rw [dist_self,mul_zero] at lim
  exact dist_le_zero.mp (ge_of_tendsto' lim bound)

end JetGeometry
