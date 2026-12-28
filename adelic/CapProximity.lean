import RankCap

/-!
# Uniform comparison implies comparison on indicators

The subspaces in the second model can depend on the tolerance.
Closedness of the height epigraph accounts for this choice.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] {A B : FiltrationCone F}
  {f : A.M.Hom B.M} {R : ℕ} {ξ : A} {w : ℕ → A.M.Filtration}
local notation "U" => hyperfilter ℕ
variable {ρ C c c' : ℝ} {Λ : ℝ≥0}
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
open Multiplicity (represents_indicators)
open HeightGeometry.Rate
local notation "pt(" S ")" => (ofFamily U (fun k => RealFiltration.indicator (S k)))
local notation "mul₀(" j ")" => ((Nat.factorial j):ℝ)
local notation "fact" => (fun k : ℕ => (Nat.factorial k:ℝ≥0))
variable {q p : ℕ → ℝ≥0} {a : ℝ} {S : ℕ → A.M.Sub Unit}

theorem of_cap_proximity (hq : ∀ k, 0 < q k) (lq : Tendsto q U atTop)
    (ha : 0 ≤ a) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, ∃ X : A.M.Sub Unit,
      IsDefinableFrom A.steps X ∧ -A.boxDeg 0 X / q k ≤ a + ε ∧ dist X (S k) ≤ ε) :
    At (X := A) q pt(S) a := by
  apply (Rate.closed q A).closure_subset
  refine Metric.mem_closure_iff.mpr fun ε pos => ?_
  let δ := min (ε/2) ((ε/2)^2)
  have dp : 0 < δ := by unfold δ; positivity
  let good (k : ℕ) := ∃ X : A.M.Sub Unit, IsDefinableFrom A.steps X ∧
    -A.boxDeg 0 X / q k ≤ a + δ ∧ dist X (S k) ≤ δ
  have ex (k : ℕ) : ∃ X : A.M.Sub Unit, IsDefinableFrom A.steps X ∧
      -A.boxDeg 0 X / q k ≤ a+δ ∧ (good k → dist X (S k) ≤ δ) := by
    by_cases g : good k
    · obtain ⟨X,d,l,r⟩ := g
      exact ⟨X,d,l,fun _ => r⟩
    exact ⟨⊥,.bot,by simpa using add_nonneg ha dp.le,fun r => (g r).elim⟩
  choose X d l near using ex
  refine ⟨(pt(X),a+δ),(binary_degree hq lq X _).mpr
    ⟨X,fun _ => a+δ,by simp,tendsto_const_nhds,fun k => ⟨d k,l k⟩⟩,?_⟩
  rw [Prod.dist_eq]
  apply max_lt
  · change dist pt(S) pt(X) < ε
    rw [dist_comm]
    refine lt_of_le_of_lt (b := ε/2) ?_ (half_lt_self pos)
    apply le_of_tendsto ((represents_indicators X).tendsto_dist (represents_indicators S))
    filter_upwards [h δ dp] with k g
    rw [dist_indicator_indicator]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,(near k g).trans (min_le_right _ _)⟩
  change dist a (a+δ) < ε
  have lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self pos)
  simpa [Real.dist_eq,abs_of_pos dp] using lt

theorem CapInclusion.binary (h : CapInclusion A B f q p)
    (hq : ∀ k, 0 < q k) (lq : Tendsto q U atTop)
    (hp : ∀ k, 0 < p k) (lp : Tendsto p U atTop)
    (z : At (X := A) q pt(S) a) :
    At (X := B) p pt((fun k => f.app (S k))) a := by
  have ha := Rate.nonneg hq lq z
  refine of_cap_proximity hp lp ha fun ε pos => ?_
  have u := h (a+ε/2) (add_nonneg ha (half_pos pos).le) (ε/2) (half_pos pos)
  filter_upwards [u,approximate_binary hq lq _ z (half_pos pos)] with k uk r
  obtain ⟨X,d,l,e⟩ := r
  obtain ⟨Y,b,c,t⟩ := uk X d l
  refine ⟨Y,b,by rwa [add_assoc,add_halves] at c,?_⟩
  exact (dist_triangle _ (f.app X) _).trans
    ((add_le_add t ((dist_app_le f _ _).trans e)).trans (add_halves ε).le)

end HeightGeometry.Tower
