import PencilSize
import Bridge
import DivisorRecovery

/-!
# Determinants of two variable points after passage to the limit

All bounds hold along the given ultrafilter. Equal slopes
are allowed, with gcd(m,0) = m.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule MetricLattice RealFiltration
  CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {A C D : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)
local notation "I" => (C ⊓ D)
local notation "r" => (dim C - dim I)
local notation "U" => (hyperfilter ℕ)
local notation "Y(" a "," b ")" => (pencilSpace A C D (a : F) (b : F))
variable {p q u s : ℕ → ℤ} (left : ∀ k, IsCoprime (p k) (q k)) (right : ∀ k, IsCoprime (u k) (s k))

def pencilPoint (A C D : X.M.Sub Unit) (p q : ℕ → ℤ) : X :=
  ofFamily U fun k => indicator (pencilSpace A C D (p k : F) (q k : F))

local notation "Y₁" => (pencilPoint (X := X) A C D p q)
local notation "Y₂" => (pencilPoint (X := X) A C D u s)
local notation "N" => (fun k => pencilSize (p k) (q k))
local notation "H(" k ")" => ((Nat.factorial k : ℝ))

theorem pencil_represents (p q : ℕ → ℤ) :
    Represents (fun k => indicator Y(p k,q k)) (pencilPoint (X := X) A C D p q) := by
  exact Multiplicity.represents_indicators _

include h g left right in
theorem pencil_inner (ne : ∀ᶠ k in U, p k*s k - q k*u k ≠ 0) :
    ⟪Y₁,Y₂⟫ = dim I := by
  have lim := (pencil_represents (X := X) (A := A) (C := C) (D := D) p q).tendsto_inner
    (pencil_represents (X := X) (A := A) (C := C) (D := D) u s)
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [ne] with k hk
  have det : (p k : F)*(s k : F) - (q k : F)*(u k : F) ≠ 0 := by
    simpa using (show ((p k*s k - q k*u k : ℤ) : F) ≠ 0 from Int.cast_ne_zero.mpr hk)
  have eq : Y(p k,q k) ⊓ Y(u k,s k) = I :=
    (pencil_distinct h g ((left k).map (Int.castRingHom F))
      ((right k).map (Int.castRingHom F)) det).2
  rw [inner_indicator_indicator,eq]

include ha hc hd h g left right in
theorem pencil_profile (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
    (f : ℕ → ℝ) (big : Tendsto f U atTop)
    {b : ℝ} (rate : Tendsto (fun k => Real.log (m k) / f k) U (𝓝 b)) :
    Tendsto (fun k => Real.log ((m k).gcd (p k*s k-q k*u k).natAbs) / f k * r) U
      (𝓝 (b * ((movingDivisor X m).pair Y₁ Y₂ - dim I))) := by
  obtain ⟨E,price⟩ := pencil_divisor_formula ha hc hd h g
  have y := pencil_represents (X := X) (A := A) (C := C) (D := D) p q
  have x := pencil_represents (X := X) (A := A) (C := C) (D := D) u s
  have a := moving_limit X m f y x rate
  have z := a.add (rate.mul ((y.tendsto_inner x).sub_const (dim I)))
  rw [BusemannPairing.excess,one_mul,← mul_add,sub_add_sub_cancel] at z
  have small := big.const_div_atTop E
  have lo := z.sub small
  have hi := z.add small
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  all_goals
    filter_upwards [big.eventually (eventually_ge_atTop 0)] with k hk
    simp only [div_mul_eq_mul_div,← sub_div,← add_div]
    apply div_le_div_of_nonneg_right _ hk
    have bound := abs_le.mp (price _ _ _ _ (left k) (right k) (m k) (hm k))
    linarith only [bound.1,bound.2]

end JetGeometry
