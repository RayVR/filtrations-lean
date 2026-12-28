import BinaryPrices
import PriceKernel

/-!
# Finite calibration leaves distinct absolute degrees

Each test subspace can be in a different finite power. The two
prices agree for every choice of radii on those subspaces and
give the same limit height on the entire cone. A threshold
of one fixed binary site distinguishes the degrees.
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
variable {η : F.model.Definable → ℝ} {b : ℝ}
  (ok : Allowed F.localLattices η)
  (room : ∀ {H : Type} [Fintype H] (V : H → F.model.steps),
    η (box V) ≤ Fintype.card H*(Real.log 2-b))
  (disjoint : ∀ i j, i ≠ j → dim (X i ⊓ X j) = 0)
  (mass : ∀ i, 0 < dim (X i))
open Tower FiltrationCone
local notation "H₀" => ({φ // Allowed (LocalLogVolumeFamily.localLattices F) φ})
local notation "mdl(" f ")" => (realize F (Subtype.property f))
local notation "cone(" f ")" => (FiltrationCone.mk mdl(f))
local notation "val₀(" f "," l "," U ")" => (AdelicModel.boxDeg mdl(f) l U)

local notation "std" => (Finsupp.single ((2,0) : Site) (Real.sqrt (Real.log 2))⁻¹)
local notation "probe(" F "," a ")" => (RealFiltration.step
  (GaussianModel.filtration (GaussianLogVolume.model (LocalLogVolumeFamily.toGaussianLogVolume F)) (PartitionProfile.ofCoeffs std)) a)

variable (visible : ∀ i, ∀ C : Sublattice (F.model.M.Sub Unit),
      IsClosed (C : Set (F.model.M.Sub Unit)) →
      (∀ ξ, (F.model.filtration (Discrete.PartitionProfile.ofCoeffs ξ)).StepsIn C) → X i ∈ C)

include away parts fixed ok room disjoint mass visible in
theorem finite_calibration
    (positive : 0 < b) (more : Fintype.card J < Fintype.card T)
    (D : J → F.model.Definable) :
    ∃ f g : H₀,
      (∀ j, ∀ l : (D j).ι → ℝ, val₀(f,l,((D j).sub)) = val₀(g,l,((D j).sub))) ∧
      SameSweeps mdl(f) mdl(g) ∧
      (∀ x : cone(f), ∀ Λ : ℝ≥0,
        lipschitzHeight («A» := cone(f)) Λ x = lipschitzHeight («A» := cone(g)) Λ x) ∧
      (∀ x : cone(f), ∀ a, HeightLE («X» := cone(f)) x a ↔ HeightLE («X» := cone(g)) x a) ∧
      ∃ a : ℝ, ∀ l : Unit → ℝ, val₀(f,l,probe(F,a)) ≠ val₀(g,l,probe(F,a)) := by
  let p : Matrix J T ℝ := Matrix.of fun j i => rank(((D j).sub),(X i))
  obtain ⟨u,v,pu,pv,su,sv,e,d⟩ := small_collision p more positive
  let f : H₀ := ⟨_,central_price away parts fixed u ok room pu su⟩
  let g : H₀ := ⟨_,central_price away parts fixed v ok room pv sv⟩
  refine ⟨f,g,?_,?_,?_,?_,distinguish_binary F away parts fixed u ok room pu su
    disjoint mass v pv sv visible d⟩
  · intro j l
    apply (central_difference F away parts fixed u ok room pu su v pv sv (D j).mem l).mpr
    have a := congrFun e j
    simpa only [p,mulVec,dotProduct,Matrix.of_apply,mul_comm] using! a
  · intro R H _ _ q d y w
    rfl
  · intro x Λ
    exact (central_limit F away parts fixed u ok room pu su x Λ).symm.trans
      (central_limit F away parts fixed v ok room pv sv x Λ)
  intro x a
  exact (central_height F away parts fixed u ok room pu su x a).symm.trans
    (central_height F away parts fixed v ok room pv sv x a)

end HeightGeometry.Prices
