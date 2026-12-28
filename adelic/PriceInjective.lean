import PartLimit

/-!
# Unit degrees distinguish all weights on disjoint summands

A central summand need not itself be definable. Its dimension
as a function of the test subspace is continuous. Agreement on
the dense family of definable subspaces therefore suffices.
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

include disjoint mass in
theorem cost_injective
    (same : ∀ U : F.model.M.Sub Unit, IsDefinableFrom F.model.steps U → W(u,U) = W(v,U)) :
    u = v := by
  classical
  have closed : IsClosed {U : F.model.M.Sub Unit | W(u,U) = W(v,U)} := by
    apply isClosed_eq <;> fun_prop
  have all (U : F.model.M.Sub Unit) : W(u,U) = W(v,U) :=
    closure_minimal (fun _ m => same _ m) closed (F.dense_isDefinableFrom Unit U)
  have read (w : T → ℝ) (i : T) : W(w,(X i)) = w i * dim (X i) := by
    simp only [Sub.pow_unit]
    rw [Finset.sum_eq_single i]
    · rw [inf_idem]
    · intro j _ ne
      rw [disjoint i j ne.symm,mul_zero]
    simp
  funext i
  exact mul_right_cancel₀ (mass i).ne' ((read u i).symm.trans ((all (X i)).trans (read v i)))

include away parts fixed ok room pos small nonneg short in
theorem central_difference {U : F.model.M.Sub I}
    (inside : IsDefinableFrom F.model.steps U) (l : I → ℝ) :
    (B).boxDeg l U = (C).boxDeg l U ↔ W(u,U) = W(v,U) := by
  rw [central_box F away parts fixed u ok room pos small l inside,
    central_box F away parts fixed v ok room nonneg short l inside]
  exact sub_right_inj

include away parts fixed ok room pos small disjoint mass nonneg short in
theorem distinguish_prices (ne : u ≠ v) :
    ∃ U : F.model.M.Sub Unit, IsDefinableFrom F.model.steps U ∧
      ∀ l : Unit → ℝ, (B).boxDeg l U ≠ (C).boxDeg l U := by
  have found : ∃ U : F.model.M.Sub Unit, IsDefinableFrom F.model.steps U ∧ W(u,U) ≠ W(v,U) := by
    by_contra! h
    exact ne (cost_injective F u disjoint mass v h)
  obtain ⟨U,d,e⟩ := found
  exact ⟨U,d,fun l k => e ((central_difference F away parts fixed u ok room pos small v nonneg short d l).mp k)⟩

end HeightGeometry.Prices
