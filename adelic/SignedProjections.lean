import PairedDyadic

/-!
# Joint distributions of two finite sums from arbitrary frames

For a pair of sums, the joint upper tails are the
intersection ranks. Every real linear combination
of the two readings has a centered Gaussian mixture
law. The variance measure here may depend on the
linear combination.
-/

noncomputable section
open Discrete Discrete.PartitionProfile CatZeroCone
open scoped CatZeroCone RealInnerProductSpace NNReal
namespace HeightGeometry.Frame

variable {K : Type} [Field K] {G : GaussianModel K} {x y z w : G.M.Filtration}
local notation "C(" i "," x ")" => (Symmetry.copy i • x)
local notation "R(" a "," x ")" => (Symmetry.rotation a • x)
local notation "self(" x ")" =>
  (GaussianModel.IsSelfSimilar (G := G) (fun c : ℝ≥0 => c • x))
local notation "dot(" a "," i ")" => ((UnitPair.toFun a i : ℝ≥0) : ℝ)
local notation "emb(" x "," y ")" => (C(0,x) ∔ C(1,y))

namespace ProfileSum
open Set Function Filter
variable {e f : ℕ ↪ ℕ} {σ τ : Symmetry}

open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration FlatLaw
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (G.M.Sub Unit)} {E : G.M.Sub Unit → Set Ω}
  (h : Law D P E) (flat : IsFlat {x : G.M.Filtration | x.StepsIn D})
local notation "r(" x ")" => (FlatLaw.read E x)
local notation "size(" k ")" => (NNReal.sqrt ((2:ℝ≥0)^k))
local notation "double(" a "," k "," x ")" => (a • (size(k) • x))
local notation "valAt(" a "," x ")" => (FlatLaw.read E (a • x))

open RankModule ValuedModule
open scoped ENNReal
local notation "both(" x "," y ")" => (fun ω => (r(x) ω,r(y) ω))
local notation "both₀(" s "," x "," y ")" =>
  (fun ω => ((s : ℝ)*r(x) ω,(s : ℝ)*r(y) ω))
local notation "meet(" x "," y "," a "," b ")" =>
  ((RealFiltration.step x a) ⊓ (RealFiltration.step y b))

open Mixture
local notation "atP(" i "," x ")" => (place i • x)
local notation "score(" a "," b "," x "," y ")" =>
  (fun ω : Ω => a * FlatLaw.read E x ω + b * FlatLaw.read E y ω)
local notation "coord(" i "," x ")" => (FlatLaw.read E (place i • x))


theorem signed_projections (u : ProfileSum G x) (v : ProfileSum G y) :
    ∃ (Ω : Type 1) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω) (X Y : Ω → ℝ),
      Measurable X ∧ Measurable Y ∧
      (∀ a b, Measure.real (P : Measure Ω) {ω | a ≤ X ω ∧ b ≤ Y ω} =
        dim meet(x,y,a,b)) ∧
      (∀ a b : ℝ, ∃ ρ : ProbabilityMeasure ℝ≥0,
        IdentDistrib (fun ω => a * X ω + b * Y ω) sample P (joint ρ) ∧
        Integrable (fun r : ℝ≥0 => (r:ℝ)) ρ ∧
        (∫ r : ℝ≥0, (r:ℝ) ∂ρ) = ∫ ω, (a * X ω + b * Y ω)^2 ∂P) := by
  obtain ⟨T,t,p⟩ := pair_flat u v
  obtain ⟨D,d,f,m⟩ := t.exists_isDistributive
  have z := m _ t.zero_mem
  have top : ⊤ ∈ D := by simpa only [step_zero,le_refl,ite_true] using! z 0
  have bot : ⊥ ∈ D := by simpa [step_zero,not_le.mpr (show (0:ℝ) < 1 from one_pos)] using! z 1
  obtain ⟨Ω,mΩ,P,E,h⟩ := representation d top bot (one G)
  have i (k) := m _ (p k).1
  have j (k) := m _ (p k).2
  exact ⟨Ω,mΩ,P,_,_,h.measurable _,h.measurable _,
    fun a b => sym_mass h a b (place 0) (i 0) (j 0),pair_mixture h f u v i j top bot⟩

end ProfileSum
end HeightGeometry.Frame
