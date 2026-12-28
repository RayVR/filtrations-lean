import RankRecovery
import ParabolicQuadrature

/-!
# The marked filtration from intersection ranks

For centered weights the scalar values and their first variations
recover the entire filtration, including its directions.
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

theorem parabolic_response (y : B) :
    y = boundedPart (hnFiltration ν z) ↔ RankResponse (Subbundle.finiteDegree M) Γ y := by
  have bot (k : ℕ) : Γ k ⊥ = 0 := by
    simp [parabolicDegree_indicator,BundleFiltration.localDegree]
  exact rank_recovery Subbundle.top_mem_finiteDegree (marked_minimum ν z).1 bot
    (parabolic_exact ν z) y

end HeightGeometry.Layers

open NumberField FiltrationCone Discrete ModP

namespace HeightGeometry

theorem centered_response {F I : Type} [Field F] [NumberField F] [Fintype I]
    {X : FiltrationCone F} (ν : I ↪ OnePoint F) (z : I → X) [∀ i, IsCentered (z i)]
    (y : LimitBundleFiltration X) :
    let g := fun (k : ℕ) (A : Subbundle X.M) =>
      BundleFiltration.parabolicDegree ν (fun i => (k.factorial:ℝ≥0) • (z i).out k)
        (indicator A) / (k.factorial:ℝ)
    y = hnFiltration ν z ↔ RankResponse (Subbundle.finiteDegree X.M) g y := by
  have eq := Layers.parabolic_response ν z y
  rw [fixed_hn ν (fun i => centered_fixed (z i))] at eq
  exact eq

end HeightGeometry
