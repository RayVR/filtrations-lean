import PartDegree

/-!
# Central prices disappear from the limit height

One coordinate suffices for testing limit heights.
The cost on it is between zero and the total weight.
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

include away parts fixed ok room pos small

theorem central_bounds :
    UnitLower C₀ C₁ 1 b ∧ UnitLower C₁ C₀ 1 0 := by
  have all {R J : Type} [Fintype R] [Fintype J] (s : J → Mark)
      (q : Matrix R J (𝓞 K)) (p : Matrix Unit J (𝓞 K)) :
      unitValue A s q p - b ≤ unitValue B s q p ∧ unitValue B s q p ≤ unitValue A s q p := by
    let U := ((markedBox A s).infKer (q.mapAlgebraMap K)).map (p.mapAlgebraMap K)
    have d : IsDefinableFrom F.model.steps U :=
      ((marked_definable A s).infKer _).map _
    have one : dim U ≤ 1 := by simpa using! dim_mono (le_top (a := U))
    have pb : 0 ≤ b := (Finset.sum_nonneg fun i _ => pos i).trans small
    obtain ⟨l,r⟩ := part_cost (G := F.model) (X := X) u pos small U
    change (A).boxDeg 0 U - b ≤ (B).boxDeg 0 U ∧ (B).boxDeg 0 U ≤ (A).boxDeg 0 U
    rw [central_box F away parts fixed u ok room pos small 0 d]
    exact ⟨sub_le_sub le_rfl (r.trans (mul_le_of_le_one_right pb one)),sub_le_self _ l⟩
  constructor
  · intro H J _ _ s q p
    rw [one_mul]
    exact sub_le_iff_le_add.mp (all s q p).1
  intro H J _ _ s q p
  rw [one_mul,add_zero]
  exact (all s q p).2

theorem central_limit (x : C₀) (Λ : ℝ≥0) :
    lipschitzHeight («A» := C₀) Λ x = lipschitzHeight («A» := C₁) Λ x := by
  let m := (1 : F.model.M.Hom F.model.M)
  have hf : PreservesMarks A B m := fun _ => rfl
  have hg : PreservesMarks B A m := fun _ => rfl
  have e : m.subspaceHom.mapUltralimit x = x :=
    (m.subspaceHom.represents_mapUltralimit x.represents_out).unique x.represents_out
      (fun _ => RealFiltration.ext fun _ => rfl)
  obtain ⟨r,s⟩ := central_bounds F away parts fixed u ok room pos small
  have l := limit_eq («A» := C₀) («B» := C₁) hf hg r.relative s.relative Λ x
  exact l.trans (congrArg (fun z : C₀ => lipschitzHeight («A» := C₁) Λ z) e)

theorem central_height (x : C₀) (a : ℝ) :
    HeightLE («X» := C₀) x a ↔ HeightLE («X» := C₁) x a := by
  unfold HeightLE NearHeightLE
  exact forall_congr' fun Λ => by rw [central_limit F away parts fixed u ok room pos small x Λ]

end HeightGeometry.Prices
