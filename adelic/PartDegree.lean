import PartPrice
import ShiftLimit

/-!
# A central price changes each box degree by a dimension

The change depends on the subspace alone. In particular,
the same presentation attains either degree when it attains one.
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

include away parts fixed ok room pos small

theorem central_presentation (U : F.model.M.Sub I) (D : (A).Presentation U) :
    let E : (B).Presentation U := ⟨D.A,D.p,D.q,D.map_eq⟩
    E.deg = D.deg - W(u,U) := by
  intro E
  have k := cost_nullity away parts u D.A.sub (D.p.mapAlgebraMap K)
  erw [D.map_eq] at k
  have a : W(u,U) + bump(u,(D.kernel)) = bump(u,(D.A)) := k
  change η D.kernel + bump(u,(D.kernel)) + D.index - (η D.A + bump(u,(D.A))) -
    Real.log D.q * dim U =
    η D.kernel + D.index - η D.A - Real.log D.q * dim U - W(u,U)
  linarith only [a]

theorem central_box {U : F.model.M.Sub I}
    (l : I → ℝ) (d : IsDefinableFrom F.model.steps U) :
    (B).boxDeg l U = (A).boxDeg l U - W(u,U) := by
  have m := nonempty_fitsIn (𝒜 := A) (S := U) d l
  have n := nonempty_fitsIn (𝒜 := B) (S := U) d l
  apply le_antisymm
  · apply ciSup_le
    rintro ⟨D,a⟩
    let E : (A).Presentation U := ⟨D.A,D.p,D.q,D.map_eq⟩
    have h : E.FitsIn l := a
    exact (central_presentation F away parts fixed u ok room pos small U E).le.trans
      (sub_le_sub h.le_boxDeg le_rfl)
  rw [sub_le_iff_le_add]
  apply ciSup_le
  rintro ⟨D,a⟩
  let E : (B).Presentation U := ⟨D.A,D.p,D.q,D.map_eq⟩
  have h : E.FitsIn l := a
  exact sub_le_iff_le_add.mp ((central_presentation F away parts fixed u ok room pos small U D).symm.le.trans
    h.le_boxDeg)

end HeightGeometry.Prices
