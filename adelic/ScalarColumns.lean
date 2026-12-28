import ScalarLayer
import SharedRow

/-!
# Two blocks of scalar columns

A full block of order n adds the ball of order n
to the image. A second block from the same ideal
does not enlarge the image at that place.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  (p : Matrix I J (𝓞 F)) (U : A.M.Sub J) {a b : 𝓞 F} {n m : ℕ} [NeZero m]

local notation "Q(" k ")" => (adicQuotient (𝓞 F) P k)
local notation "Ξ(" k ")" => (adicFiltration (𝓞 F) I P k)
local notation "c(" a ")" => (a • (1 : Matrix I I (𝓞 F)))


def withScalars (a b : 𝓞 F) := (p.fromCols c(a)).fromCols c(b)

def withSpaces (I : Type) [Fintype I] (U : A.M.Sub J) :=
  (U.directSum (⊤ : A.M.Sub I)).directSum (⊤ : A.M.Sub I)

theorem enlarged (a b : 𝓞 F) :
    (((L).reduction m).app (withSpaces A I U)).map (withScalars p a b) =
      ((((L).reduction m).app U).map p ⊔ (⊤ : (Q(m)).Sub I).map c(a)) ⊔
        (⊤ : (Q(m)).Sub I).map c(b) := by
  rw [withSpaces,withScalars,reduced_sum,reduced_sum,Reduction.app_top]

theorem scalar_ball (ha : a ≠ 0) (u : divisor a v = n) (h : n ≤ m) :
    (⊤ : (Q(m)).Sub I).map c(a) = (Ξ(m)).step (-(m:ℝ)+n) := by
  have k := scalar_layer A v ha u h (⊤ : A.M.Sub I)
  rw [Reduction.app_top,top_inf_eq] at k
  exact k

theorem enlarged_here (ha : a ≠ 0) (u : divisor a v = n)
    (hb : b ∈ v.asIdeal^n) (h : n ≤ m) :
    (((L).reduction m).app (withSpaces A I U)).map (withScalars p a b) =
      (((L).reduction m).app U).map p ⊔ (Ξ(m)).step (-(m:ℝ)+n) := by
  have k := map_step_adicFiltration_le (ι := I) («P» := P) (c := b) m
    ((A.lattices v).pow_le_annihilator n hb) (-(m:ℝ))
  rw [adic_top m le_rfl] at k
  rw [enlarged,scalar_ball A v ha u h,sup_eq_left.mpr (k.trans le_sup_right)]

theorem unit_image (ha : a ≠ 0) (u : divisor a v = 0) :
    (⊤ : (Q(m)).Sub I).map c(a) = ⊤ := by
  rw [scalar_ball A v ha (n := 0) (by simpa using u) (Nat.zero_le m),Nat.cast_zero,
    add_zero,adic_top m le_rfl]

theorem enlarged_there
    (h : (a ≠ 0 ∧ divisor a v = 0) ∨ (b ≠ 0 ∧ divisor b v = 0)) :
    (((L).reduction m).app (withSpaces A I U)).map (withScalars p a b) = ⊤ := by
  rw [enlarged]
  rcases h with h|h
  · rw [unit_image A v h.1 h.2,sup_top_eq,top_sup_eq]
  rw [unit_image A v h.1 h.2,sup_top_eq]

end HeightGeometry.Tower
