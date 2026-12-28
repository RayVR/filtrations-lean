import BalancedLeaves

/-!
# The same permutation works for both sums

A bijection identifies the leaves with any finite
set of the required size. Move the leaves for both
points at once. The same symmetry gives both sums.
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


local notation "atPos(" i "," x ")" => (place i • x)
local notation "atSet(" s "," x ")" =>
  (fun ω : Ω => ∑ i ∈ s, FlatLaw.read E (place i • x) ω)

include h flat in
theorem dyadic_pair (u : ProfileSum G x) (v : ProfileSum G y)
    (left : ∀ i, atPos(i,x).StepsIn D) (right : ∀ i, atPos(i,y).StepsIn D)
    (s : Finset ℕ) {k : ℕ} (n : s.card = 2^k) :
    ∃ σ : Symmetry,
      double(σ,k,x).StepsIn D ∧ r(double(σ,k,x)) =ᵐ[P] atSet(s,x) ∧
      double(σ,k,y).StepsIn D ∧ r(double(σ,k,y)) =ᵐ[P] atSet(s,y) := by
  obtain ⟨I,fi,b,p,σ,c,hp,leaves⟩ := balanced h flat k
  let j : I ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,n,c])
  let e : ℕ ↪ ℕ := b.symm.toEmbedding.trans
    (((j.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))).prodMap (.refl ℕ)).trans
      (Function.Embedding.mk _ positions))
  have pos (i) : (slot b.toEmbedding i).trans e = index (j i) := by
    ext m
    change index (j (b.symm (b (i,m))).1) (b.symm (b (i,m))).2 = index (j i) m
    rw [b.symm_apply_apply]
  have goes (i) : Carries ((slot b.toEmbedding i).trans e) (place (j i)) := by
    rw [pos]
    exact site_index _
  obtain ⟨D₀,move₁,move₂⟩ := ((eventually_all.2 fun i => (hp i).transport (goes i) u).and
    (eventually_all.2 fun i => (hp i).transport (goes i) v)).exists
  let τ := Symmetry.ofLocalPerm (relabelOn e D₀)
  have sum {z : G.M.Filtration} (w : ProfileSum G z) (steps : ∀ i, atPos(i,z).StepsIn D)
      (moved : ∀ i, τ • p i • z = atPos((j i),z)) :
      double((τ * σ),k,z).StepsIn D ∧ r(double((τ * σ),k,z)) =ᵐ[P] atSet(s,z) := by
    rw [mul_smul]
    obtain ⟨a,l⟩ := leaves w τ (fun i => by rw [moved]; exact steps _)
    refine ⟨a,?_⟩
    filter_upwards [l] with ω b
    rw [b]
    simp_rw [moved]
    exact (Equiv.sum_comp j (fun t => r(atPos(t,z)) ω)).trans
      (s.sum_attach (fun t => r(atPos(t,z)) ω))
  exact ⟨τ*σ,(sum u left move₁).1,(sum u left move₁).2,sum v right move₂⟩

end ProfileSum
end HeightGeometry.Frame
