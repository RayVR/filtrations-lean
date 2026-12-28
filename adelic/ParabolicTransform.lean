import DegreeTransform
import SectionExchange
import ParabolicRaw

/-!
# All regular degree bounds from rank values

At the marked points, the gain is the sum of the local degrees.
Subtract it from the global cost. The supremum of the same
quadratic losses as for arithmetic height gives this difference.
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
local notation "markAt(" k ")" =>
  (fun i => scale (Ultrapower M.Filtration) k • Ultralimit.out (z i) k)
local notation "Γ" => (fun (k : ℕ) (A : Subbundle M) =>
  BundleFiltration.parabolicDegree ν markAt(k) (indicator A) / (scale (Ultrapower M.Filtration) k : ℝ))
local notation "P" => degreeSupport (Subbundle.finiteDegree M) Γ

local notation "D₀" => (Subbundle.finiteDegree M : Set (Subbundle M))
local notation "E" => Degree.witnesses (Subbundle.finiteDegree M) Γ

theorem parabolic_linear (p : B) (c : ℝ) (mem : (p,c) ∈ closure E) :
    -c ≤ (∑ i, ‖z i‖)*‖p‖ := by
  have pos := ((parabolic_epigraph ν z p c).mp mem).2.nonneg
  rw [sum_mul]
  apply le_trans (b := gain(p)) (by linarith only [pos])
  exact sum_le_sum fun i _ => localParabolicDegree_le_norm_mul_norm (ν i) (z i) p

theorem degree_from_ranks (y : B) (b : ℝ) :
    boundedPart y = y ∧ y.DegreeLE b ↔ ∀ t : ℝ, 0 < t →
      ‖y‖^2 - rankValue D₀ (Degree.tilt Γ y t) ≤ 2*t*(b-gain(y)) := by
  have zero (k : ℕ) : Γ k ⊥ = 0 := by
    simp [parabolicDegree_indicator,BundleFiltration.localDegree]
  have eq := Degree.epigraph_from_ranks (D := D₀)
    Subbundle.top_mem_finiteDegree Subbundle.bot_mem (fun _ a _ b => Sublattice.inf_mem a b)
    (fun _ a _ b => Sublattice.sup_mem a b) (section_exchange ν z) zero
    (parabolic_linear ν z) y (b-gain(y))
  rw [parabolic_epigraph,sub_add_cancel] at eq
  exact eq

end HeightGeometry.Layers
