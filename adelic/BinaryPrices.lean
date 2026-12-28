import PriceInjective
import BinaryTraces

/-!
# A single bit identifies the prices on disjoint variance events

This statement concerns the specific changes of height
obtained by weighting the central parts. Each radius works
on its own. The distinguishing threshold works at all radii.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix Discrete Gaussian
open GaussianModel.Definable GlobalLattices
open scoped NNReal
namespace HeightGeometry.Prices
variable {K : Type} [Field K] [NumberField K] {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
  (F : LocalLogVolumeFamily K) {X Y : T → F.model.M.Sub Unit}
  (away : ∀ i, X i ⊓ Y i = ⊥)
  (parts : ∀ i, ∀ {H : Type} [Fintype H] (U : F.model.M.Sub H),
    (U ⊓ (X i).pow H) ⊔ (U ⊓ (Y i).pow H) = U)
  (fixed : ∀ i, ∀ g : LocalPerm, (F.model.action (PartitionProfile.Symmetry.ofLocalPerm g)).app (X i) = X i)
local notation "part(" U "," X ")" => (U ⊓ Sub.pow X _)
local notation "rank(" U "," X ")" => (dim part(U,X))
variable (u : T → ℝ)
local notation "W(" u "," U ")" => (∑ i : T, u i * rank(U,(X i)))
local notation "bump(" u "," A ")" => W(u,(GaussianModel.Definable.sub A))
variable {η : F.model.Definable → ℝ} {b : ℝ}
  (ok : Allowed F.localLattices η)
  (room : ∀ {H : Type} [Fintype H] (V : H → F.model.steps),
    η (box V) ≤ Fintype.card H*(Real.log 2-b))
  (pos : ∀ i, 0 ≤ u i) (small : ∑ i, u i ≤ b)
local notation "A" => (realize F ok)
local notation "pay(" u ")" => (central_price away parts fixed u ok room pos small)
local notation "B" => (realize F pay(u))
open AdelicModel
open Tower FiltrationCone CatZeroCone CatZeroCone.Ultralimit RealFiltration
local notation "C₀" => (FiltrationCone.mk A)
local notation "C₁" => (FiltrationCone.mk B)
local notation "Mark" => (PartitionProfile × ℝ)

variable (disjoint : ∀ i j, i ≠ j → dim (X i ⊓ X j) = 0)
  (mass : ∀ i, 0 < dim (X i)) (v : T → ℝ)
  (nonneg : ∀ i, 0 ≤ v i) (short : ∑ i, v i ≤ b)
local notation "C" => (realize F (central_price away parts fixed v ok room nonneg short))
local notation "C₂" => (FiltrationCone.mk C)

local notation "std" => (Finsupp.single ((2,0) : Site) (Real.sqrt (Real.log 2))⁻¹)
local notation "probe(" F "," a ")" => (RealFiltration.step
  (GaussianModel.filtration (GaussianLogVolume.model (LocalLogVolumeFamily.toGaussianLogVolume F)) (PartitionProfile.ofCoeffs std)) a)

variable (visible : ∀ i, ∀ D : Sublattice (F.model.M.Sub Unit),
      IsClosed (D : Set (F.model.M.Sub Unit)) →
      (∀ ξ, (F.model.filtration (Discrete.PartitionProfile.ofCoeffs ξ)).StepsIn D) → X i ∈ D)

theorem probe_definable (a : ℝ) :
    IsDefinableFrom F.model.steps probe(F,a) :=
  IsDefinableFrom.of_mem (𝒰 := F.model.steps) ⟨(PartitionProfile.ofCoeffs std,a),rfl⟩

include fixed pos disjoint mass nonneg visible ok in
theorem binary_weights (eq : ∀ a, W(u,probe(F,a)) = W(v,probe(F,a))) : u = v := by
  classical
  obtain ⟨D,d,c,t,e,s,l⟩ := Frame.minimal_flat A
  simp only [Sub.pow_unit] at eq
  have k := Frame.binary_traces A s c t e l d X u fixed pos X v fixed nonneg eq
  have r (w : T → ℝ) (i : T) :
      (∑ j, w j * dim (X i ⊓ X j)) = w i * dim (X i) := by
    rw [Finset.sum_eq_single i]
    · rw [inf_idem]
    · intro j _ ne
      rw [disjoint i j ne.symm,mul_zero]
    simp
  funext i
  exact mul_right_cancel₀ (mass i).ne'
    ((r u i).symm.trans ((k _ (visible i D c s)).trans (r v i)))

include away parts fixed ok room pos small disjoint mass nonneg short visible in
theorem distinguish_binary (ne : u ≠ v) :
    ∃ a : ℝ, ∀ l : Unit → ℝ, (B).boxDeg l probe(F,a) ≠ (C).boxDeg l probe(F,a) := by
  by_contra! e
  apply ne
  apply binary_weights F fixed u ok pos disjoint mass v nonneg visible
  intro a
  obtain ⟨l,h⟩ := e a
  exact (central_difference F away parts fixed u ok room pos small v nonneg short
    (probe_definable F a) l).mp h

end HeightGeometry.Prices
