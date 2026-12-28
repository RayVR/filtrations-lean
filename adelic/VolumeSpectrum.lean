import MatrixSlopes

/-!
# Matrix tables and the resulting log volumes

The two constructions below use the global and local mean
slopes of the Gaussian model. A joint table that meets the
small-scale tests specifies exactly one such family.
-/

noncomputable section
open Filter NumberField IsDedekindDomain Discrete ValuedModule Tensor Gaussian
  Gaussian.GaussianRank Gaussian.RankFamily Real Finset
open scoped House

namespace HeightGeometry.Slopes

open Means
variable {K : Type} [Field K] [NumberField K]
local notation "R" => RankFamily K
local notation "L" => smallScaleFilter K
local notation "M" => ((RankFamily K → ℝ) →ₗ[ℝ] ℝ)

private theorem volumes_eq {O : Type} [CommRing O] {F G : ConvexLogVolume O}
    (eq : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ O) p, F.vol v p = G.vol v p) :
    F = G := by
  rcases F with ⟨⟨_,_,_,_⟩,_,_,_⟩
  rcases G with ⟨⟨_,_,_,_⟩,_,_,_⟩
  rw [ConvexLogVolume.mk.injEq,LogVolume.mk.injEq]
  funext ρ κ _ _ v p
  exact eq v p

theorem data_injective : Function.Injective (data (K := K)) := by
  intro F G eq
  have gen : F.toConvexLogVolume = G.toConvexLogVolume :=
    volumes_eq fun v p => congrFun eq (.global v p)
  have primes : F.Δ = G.Δ :=
    funext fun 𝔭 => volumes_eq fun v p => congrFun eq (.prime 𝔭 v p)
  rcases F with ⟨⟨_,_,_,_⟩,_,_,_⟩
  rcases G with ⟨⟨_,_,_,_⟩,_,_,_⟩
  rw [LocalLogVolumeFamily.mk.injEq,GaussianLogVolume.mk.injEq]
  exact ⟨gen,primes⟩

/-- Apply the public mean-slope maps to a specified admissible mean. -/
def family {ν : M} (h : Admissible ν) : LocalLogVolumeFamily K := by
  let F := gaussianMeanSlope h.1 h.2.1
  let D 𝔭 := meanDilationSlope (·.rankAt 𝔭) h.1 h.2.1 fun _ _ => rfl
  refine {
    F with
    Δ := D
    hasOrderGE := fun 𝔭 e a ha => congrArg ν (funext (·.hasOrderGE 𝔭 e a ha))
    sum_loss_mem_Icc := ?_ }
  intro P ρ κ _ _ v hv p
  have eq : ν (weightedLoss P v p) = ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
      (F.vol (v.mapAlgebraMap K) p - (D 𝔭).vol (v.mapAlgebraMap _) p) := by
    simp [weightedLoss,F,D,gaussianMeanSlope,meanDilationSlope]
  rw [← eq]
  exact ⟨h.1.le_apply (boundedAtFilter_weightedLoss p hv) (.of_forall (weightedLoss_nonneg p)),
    ((admissible_iff ν).mp h).2.2 P hv p⟩

theorem family_values {ν : M} (h : Admissible ν) (m : MatrixAt K) :
    data (family h) m = ν (value m) := by cases m <;> rfl

theorem realized (a : MatrixAt K → ℝ) :
    Possible a ↔ ∃ ν : M, ∃ h : Admissible ν, data (family h) = a := by
  rw [joint]
  constructor
  · rintro ⟨ν,h,e⟩
    exact ⟨ν,h,funext fun m => (family_values h m).trans (e m)⟩
  rintro ⟨ν,h,rfl⟩
  exact ⟨ν,h,fun m => (family_values h m).symm⟩

theorem possible_iff (F : LocalLogVolumeFamily K) :
    Possible (data F) ↔ ∃ ν : M, ∃ h : Admissible ν, family h = F := by
  rw [realized]
  exact exists_congr fun _ => exists_congr fun _ => data_injective.eq_iff

theorem unique_family {a : MatrixAt K → ℝ} (ha : Possible a) :
    ∃! F : LocalLogVolumeFamily K, data F = a := by
  obtain ⟨ν,h,eq⟩ := (realized a).mp ha
  exact ⟨family h,eq,fun _ e => data_injective (e.trans eq.symm)⟩

end HeightGeometry.Slopes
