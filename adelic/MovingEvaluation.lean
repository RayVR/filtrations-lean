import StageDistance
import New.Lift.FiltrationCone.Defs

/-!
# One moving evaluation for a separable set

At each stage choose a point from any prescribed infinite
set. A single such sequence realizes all distances on the
closure of a countable family. No degree bound is required.
-/

noncomputable section
open ParabolicBundle RankModule LimitBundleFiltration Filter Topology
  CatZeroCone CatZeroCone.Ultralimit
open scoped NNReal RealInnerProductSpace

namespace JetGeometry
variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

local notation "B" => LimitBundleFiltration (Ultrapower M.Filtration)

/-- Evaluate the representative at the moving point before
the ultralimit. Equal representatives give equal values. -/
def movingFibre (s : ℕ → OnePoint K) (Ω : B) : Ultrapower M.Filtration :=
  Ω.map fun n => RealFiltration.map (Subbundle.fibre (s n))

theorem moving_rep {x : ℕ → BundleFiltration M} {Ω : B} (rep : Represents x Ω)
    (s : ℕ → OnePoint K) :
    Represents (fun n => (x n).map (Subbundle.fibre (s n))) (movingFibre s Ω) :=
  rep.map (fun n => RealFiltration.lipschitzWith_map (Subbundle.fibre (s n)))
    fun _ => RealFiltration.map_zero _

theorem moving_constant (a : OnePoint K) (Ω : B) :
    movingFibre (fun _ => a) Ω = Ω.fibre a :=
  (fibre_eq_limitFibre ..).symm

theorem moving_contraction (s : ℕ → OnePoint K) :
    IsNormPreservingContraction (movingFibre (M := M) s) where
  map_norm Ω := tendsto_nhds_unique (moving_rep Ω.represents_out s).tendsto_norm <| by
    simpa only [RealFiltration.norm_map] using Ω.represents_out.tendsto_norm
  dist_le Ω Ψ := le_of_tendsto_of_tendsto'
    ((moving_rep Ω.represents_out s).tendsto_dist (moving_rep Ψ.represents_out s))
    (Ω.represents_out.tendsto_dist Ψ.represents_out)
    fun _ => RealFiltration.dist_map_le ..

private theorem simultaneous_at_stage (X : ℕ → BundleFiltration M)
    {U : Set (OnePoint K)} (hu : U.Infinite) (n : ℕ) :
    ∃ a ∈ U, ∀ i ≤ n, ∀ j ≤ n, dist (X i) (X j) - 1 / (n + 1 : ℝ) ≤
      dist ((X i).map (Subbundle.fibre a)) ((X j).map (Subbundle.fibre a)) := by
  have good : ∀ᶠ a in (cofinite : Filter (OnePoint K)), ∀ i : Fin (n+1), ∀ j : Fin (n+1),
      dist (X i) (X j) - 1 / (n + 1 : ℝ) ≤
        dist ((X i).map (Subbundle.fibre a)) ((X j).map (Subbundle.fibre a)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact ((stage_distance (X i) (X j)).eventually_const_lt
      (sub_lt_self _ (by positivity : (0:ℝ) < 1 / (n + 1 : ℝ)))).mono fun _ h => h.le
  obtain ⟨a,ha,all⟩ := (hu.frequently_cofinite.and_eventually good).exists
  exact ⟨a,ha,fun i hi j hj => all ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩⟩

/-- One moving point suffices on any given countable family.
The permitted infinite set may depend on the stage. -/
theorem simultaneous_distance (Ω : ℕ → B) {U : ℕ → Set (OnePoint K)}
    (allowed : ∀ n, (U n).Infinite) :
    ∃ s : ℕ → OnePoint K, (∀ n, s n ∈ U n) ∧
      ∀ i j, dist (movingFibre s (Ω i)) (movingFibre s (Ω j)) = dist (Ω i) (Ω j) := by
  choose s mem good using fun n =>
    simultaneous_at_stage (fun i => (Ω i).out n) (allowed n) n
  refine ⟨s,mem,fun i j => le_antisymm ((moving_contraction s).dist_le _ _) ?_⟩
  have lim := (Ω i).represents_out.tendsto_dist (Ω j).represents_out
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have left := lim.sub small
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left ((moving_rep (Ω i).represents_out s).tendsto_dist
    (moving_rep (Ω j).represents_out s)) ?_
  filter_upwards [Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (eventually_ge_atTop i),
    Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with n hi hj
  exact good n i hi j hj

/-- The same point works on the closure of the family. -/
theorem moving_isometry (Ω : ℕ → B) {U : ℕ → Set (OnePoint K)}
    (allowed : ∀ n, (U n).Infinite) :
    ∃ s : ℕ → OnePoint K, (∀ n, s n ∈ U n) ∧
      Set.EqOn (fun z : B × B => dist (movingFibre s z.1) (movingFibre s z.2))
        (fun z => dist z.1 z.2) (closure (Set.range Ω) ×ˢ closure (Set.range Ω)) := by
  obtain ⟨s,ok,all⟩ := simultaneous_distance Ω allowed
  have cont : Continuous (movingFibre (M := M) s) :=
    (LipschitzWith.mk_one (moving_contraction s).dist_le).continuous
  refine ⟨s,ok,?_⟩
  rw [← closure_prod_eq]
  apply Set.EqOn.closure _ ((cont.comp continuous_fst).dist (cont.comp continuous_snd))
    (continuous_fst.dist continuous_snd)
  rintro ⟨x,y⟩ ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  exact all i j

/-- The distance between any pair is attained by a moving point.
The point can avoid any prescribed finite set at each stage. -/
theorem moving_distance (Ω Ψ : B) {U : ℕ → Set (OnePoint K)} (allowed : ∀ n, (U n).Infinite) :
    ∃ s : ℕ → OnePoint K, (∀ n, s n ∈ U n) ∧
      dist (movingFibre s Ω) (movingFibre s Ψ) = dist Ω Ψ := by
  obtain ⟨s,ok,all⟩ := simultaneous_distance (fun i => if i = 0 then Ω else Ψ) allowed
  exact ⟨s,ok,by simpa using all 0 1⟩

/-- Equality of all allowed moving evaluations determines the
filtration without a degree bound. -/
theorem determined_by_moving {Ω Ψ : B} {U : ℕ → Set (OnePoint K)}
    (allowed : ∀ n, (U n).Infinite)
    (same : ∀ s, (∀ n, s n ∈ U n) → movingFibre s Ω = movingFibre s Ψ) :
    Ω = Ψ := by
  obtain ⟨s,ok,eq⟩ := moving_distance Ω Ψ allowed
  exact dist_eq_zero.mp (eq.symm.trans (dist_eq_zero.mpr (same s ok)))

end JetGeometry
