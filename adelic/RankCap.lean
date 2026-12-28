import LimitGeometry
import GridRecovery

/-!
# Sublevel sets of the degree with one output coordinate

For each fixed price cap, compare the two sets of subspaces
in the rank metric. A small increase in the cap is allowed.
One implication uses an arbitrary choice of a bad subspace
at each stage. The other uses the closed epigraph.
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

def CapInclusion (A B : FiltrationCone F) (f : A.M.Hom B.M) (q p : ℕ → ℝ≥0) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, ∀ X : A.M.Sub Unit,
    IsDefinableFrom A.steps X → -A.boxDeg 0 X / q k ≤ a →
    ∃ Y : B.M.Sub Unit, IsDefinableFrom B.steps Y ∧
      -B.boxDeg 0 Y / p k ≤ a + ε ∧ dist Y (f.app X) ≤ ε

theorem dist_app_le (f : A.M.Hom B.M) (X Y : A.M.Sub Unit) :
    dist (f.app X) (f.app Y) ≤ dist X Y := by
  have u := RealFiltration.dist_map_le f.subspaceHom (indicator X) (indicator Y)
  rw [RealFiltration.map_indicator,RealFiltration.map_indicator,dist_indicator_indicator,dist_indicator_indicator] at u
  exact (Real.sqrt_le_sqrt_iff dist_nonneg).mp u

theorem map_family (f : A.M.Hom B.M) (S : ℕ → A.M.Sub Unit) :
    f.subspaceHom.mapUltralimit pt(S) = pt((fun k => f.app (S k))) := by
  exact (f.subspaceHom.represents_mapUltralimit (represents_indicators S)).unique
    (represents_indicators _) fun _ => RealFiltration.map_indicator _ _

theorem cap_necessary (hq : ∀ k, 0 < q k) (lq : Tendsto q U atTop)
    (hp : ∀ k, 0 < p k) (lp : Tendsto p U atTop)
    (h : ∀ (S : ℕ → A.M.Sub Unit) (b : ℝ), At (X := A) q pt(S) b →
      At (X := B) p pt((fun k => f.app (S k))) b) :
    CapInclusion A B f q p := by
  intro b hb ε pos
  let target (k : ℕ) (X : A.M.Sub Unit) := ∃ Y : B.M.Sub Unit, IsDefinableFrom B.steps Y ∧
    -B.boxDeg 0 Y / p k ≤ b + ε ∧ dist Y (f.app X) ≤ ε
  let good (k : ℕ) := ∀ X, IsDefinableFrom A.steps X → -A.boxDeg 0 X / q k ≤ b → target k X
  change ∀ᶠ k in U, good k
  have ex (k : ℕ) : ∃ X, IsDefinableFrom A.steps X ∧
      -A.boxDeg 0 X / q k ≤ b ∧ (target k X → good k) := by
    by_cases g : good k
    · exact ⟨⊥,.bot,by simpa using hb,fun _ => g⟩
    unfold good at g
    push Not at g
    obtain ⟨X,d,l,r⟩ := g
    exact ⟨X,d,l,fun u => (r u).elim⟩
  choose D d l t using ex
  have c := (binary_degree (X := A) hq lq D b).mpr
    ⟨D,fun _ => b,by simp,
      tendsto_const_nhds,fun k => ⟨d k,l k⟩⟩
  exact (approximate_binary hp lp _ (h D b c) pos).mono t

end HeightGeometry.Tower
