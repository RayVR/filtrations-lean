import UniformRepresentatives

/-!
# A finite interpolation criterion for a limit filtration

The data consist of flags at the allowed points of every stage.
One bounded choice of values and finite interpolation at a
common normalized degree bound are necessary and sufficient.
The theorem constructs a unique limit filtration. It does not
assume that any filtration gives the original data.
-/

noncomputable section
open ParabolicBundle RankModule LimitBundleFiltration WeightCone BundleFiltration
  CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal

namespace JetGeometry
variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {X : Type*} [CatZeroCone X] [WeightCone K M X] {D : ℝ}
  {v : ℕ → OnePoint K → M.Filtration} {U : ℕ → Set (OnePoint K)}

private theorem uniform_moving_error (inf : ∀ n, (U n).Infinite)
    {Ω : Ultrapower (BundleFiltration M)} {x : ℕ → BundleFiltration M}
    (rep : Represents x Ω)
    (trace : ∀ s : ℕ → OnePoint K, (∀ n, s n ∈ U n) →
      Represents (fun n => v n (s n)) (movingFibre s Ω)) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, ∀ t ∈ U n, dist ((x n).map (Subbundle.fibre t)) (v n t) ≤ ε := by
  classical
  have pick (n) : ∃ a ∈ U n, (dist ((x n).map (Subbundle.fibre a)) (v n a) ≤ ε →
      ∀ t ∈ U n, dist ((x n).map (Subbundle.fibre t)) (v n t) ≤ ε) := by
    by_cases good : ∀ t ∈ U n, dist ((x n).map (Subbundle.fibre t)) (v n t) ≤ ε
    · obtain ⟨a,ha⟩ := (inf n).nonempty
      exact ⟨a,ha,fun _ => good⟩
    push Not at good
    obtain ⟨a,ha,bad⟩ := good
    exact ⟨a,ha,fun h => (bad.not_ge h).elim⟩
  choose s ok test using pick
  have lim := (moving_rep rep s).tendsto_dist (trace s ok)
  rw [dist_self] at lim
  exact (lim.eventually_lt_const ep).mono fun n hn => test n hn.le

/-- An array of prescribed fibres on arbitrary infinite sets
comes from one limit object of degree at most D exactly when
a single section of the array has bounded norm and all finite
restrictions admit approximate fits at the same degree bound. -/
theorem interpolation_criterion (X : Type*) [CatZeroCone X] [WeightCone K M X]
    (v : ℕ → OnePoint K → M.Filtration) (inf : ∀ n, (U n).Infinite) (D : ℝ) :
    (∃! Ω : LimitBundleFiltration X, Ω.DegreeLE D ∧
      ∀ s : ℕ → OnePoint K, (∀ n, s n ∈ U n) →
        Represents (fun n => v n (s n)) (movingFibre s Ω)) ↔
    (∃ a : ℕ → OnePoint K, (∀ n, a n ∈ U n) ∧
      IsBoundedUnder (· ≤ ·) (hyperfilter ℕ) (fun n => ‖v n (a n)‖)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in hyperfilter ℕ, ∀ S : Finset (OnePoint K),
      (S : Set (OnePoint K)) ⊆ U n → ∃ x : BundleFiltration M, x.HasFiniteDegreeSteps ∧
        x.quotientDegree / scale X n ≤ D + ε ∧
          ∀ t ∈ S, dist (x.map (Subbundle.fibre t)) (v n t) ≤ ε := by
  constructor
  · rintro ⟨Ω,⟨⟨x,b,rep,lim,deg⟩,trace⟩,_⟩
    choose a mem using fun n => (inf n).nonempty
    refine ⟨⟨a,mem,(trace a mem).bounded⟩,fun ε ep => ?_⟩
    filter_upwards [lim.eventually_lt_const (lt_add_of_pos_right D ep),
      uniform_moving_error inf rep trace ep] with n low all
    exact fun _ sub => ⟨x n,(deg n).1,(deg n).2.trans low.le,fun _ ht => all _ (sub ht)⟩
  rintro ⟨⟨a,mem,bounded⟩,fits⟩
  obtain ⟨x,b,e,lb,le,hx,near⟩ := uniform_representatives inf fits
  have norm : IsBoundedUnder (· ≤ ·) (hyperfilter ℕ) (fun n => ‖x n‖) := by
    refine (isBoundedUnder_le_add le.isBoundedUnder_le bounded).mono_le ?_
    filter_upwards [near] with n hn
    rw [← RealFiltration.norm_map (Subbundle.fibre (a n)),Pi.add_apply]
    exact (dist_triangle _ (v n (a n)) 0).trans (add_le_add (hn _ (mem n)) le_rfl)
  let Ω : LimitBundleFiltration X := ofFamily (hyperfilter ℕ) x
  have rep : Represents x Ω := ⟨norm,rfl⟩
  have trace (s : ℕ → OnePoint K) (inside : ∀ n, s n ∈ U n) :
      Represents (fun n => v n (s n)) (movingFibre s Ω) :=
    (moving_rep rep s).congr_dist (near.mono fun n hn => hn _ (inside n)) le
  refine ⟨Ω,⟨⟨x,b,rep,lb,hx⟩,trace⟩,fun Ψ other => determined_by_moving inf ?_⟩
  exact fun s hs => (other.2 s hs).unique (trace s hs) fun _ => rfl

/-- Test a given object from the values of any representative.
There is no assumption of membership in a distinguished cone. -/
theorem ambient_degree_iff {Ω : LimitBundleFiltration X} {x : ℕ → BundleFiltration M}
    (rep : Represents x Ω) (inf : ∀ n, (U n).Infinite) :
    Ω.DegreeLE D ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in hyperfilter ℕ, ∀ S : Finset (OnePoint K),
        (S : Set (OnePoint K)) ⊆ U n → ∃ y : BundleFiltration M, y.HasFiniteDegreeSteps ∧
          y.quotientDegree / scale X n ≤ D + ε ∧
          ∀ t ∈ S, dist (y.map (Subbundle.fibre t)) ((x n).map (Subbundle.fibre t)) ≤ ε := by
  let v := fun n t => (x n).map (Subbundle.fibre t)
  have test := interpolation_criterion X v inf D
  constructor
  · intro bound
    refine (test.mp ⟨Ω,⟨bound,fun s _ => moving_rep rep s⟩,fun Ψ h => ?_⟩).2
    exact determined_by_moving inf fun s hs => (h.2 s hs).unique (moving_rep rep s) fun _ => rfl
  intro fits
  choose s mem using fun n => (inf n).nonempty
  obtain ⟨Ψ,⟨bound,trace⟩,_⟩ := test.mpr ⟨⟨s,mem,(moving_rep rep s).bounded⟩,fits⟩
  have eq : Ψ = Ω := determined_by_moving inf fun t ht =>
    (trace t ht).unique (moving_rep rep t) fun _ => rfl
  exact eq ▸ bound

end JetGeometry
