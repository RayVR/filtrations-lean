import PencilCeiling
import DivisorDiamond

/-!
# The determinant formula for the entire pencil

The two pairs and the divisor can all vary. Contact at the
determinant pays the full cost allowed by the ceiling. The
identity for gcd and lcm transfers this to every divisor.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
variable {A C D : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)

local notation "B" => (pencilSource A C D)
local notation "Z" => (splitRelation A C D)
local notation "Hor" => (A ⊓ (C ⊔ D))
local notation "I" => (C ⊓ D)
local notation "Y(" a "," b ")" => (pencilSpace A C D (a : F) (b : F))
local notation "Id" => (1 : Matrix Unit Unit (𝓞 F))
local notation "P" => (secondRow (𝓞 F))
local notation "J" => (sumRow (𝓞 F))
local notation "r" => (dim C - dim I)

include ha hc hd h g in
theorem pencil_divisor_formula :
    ∃ E : ℝ, ∀ p q u s : ℤ, IsCoprime p q → IsCoprime u s → ∀ m : ℕ, 0 < m →
      |(X.pairing m).pair (indicator Y(p,q)) (indicator Y(u,s)) -
        Real.log m * dim I - Real.log (m.gcd (p*s-q*u).natAbs) * r| ≤ E := by
  obtain ⟨K,low⟩ := pencil_divisor_contact ha hc hd h g
  obtain ⟨L,high⟩ := pencil_divisor_ceiling ha hc hd h g
  refine ⟨|K| + |L|,?_⟩
  intro p q u s left right m hm
  let n := (p*s-q*u).natAbs
  let e := fun j : ℕ => (X.pairing j).pair (indicator Y(p,q)) (indicator Y(u,s)) -
    Real.log j * dim I
  have rank : dim Y(p,q) = dim C := pencil_rank h g (left.map (Int.castRingHom F))
  have contact (j : ℕ) (dvd : j ∣ n) : Real.log j * r ≤ e j + K := by
    unfold e
    linarith only [low p q u s left right j dvd]
  have bound (j : ℕ) : e j ≤ Real.log j * r := by
    have ub : (X.pairing j).pair (indicator Y(p,q)) (indicator Y(u,s)) ≤
        Real.log j * dim Y(p,q) := by
      simpa using indicator_left_bound (X.pairing j) Y(p,q) Y(u,s)
    rw [rank] at ub
    unfold e
    linarith only [ub]
  change |e m - Real.log (m.gcd n) * r| ≤ _
  by_cases z : p*s-q*u = 0
  · have zero : n = 0 := by simp [n,z]
    rw [zero,Nat.gcd_zero_right,abs_le]
    have hit := contact m (zero.symm ▸ dvd_zero _)
    constructor <;> linarith only [hit,bound m,le_abs_self K,abs_nonneg L,abs_nonneg K]
  have hn := Int.natAbs_pos.mpr z
  have neq : (p : F) * (s : F) - (q : F) * (u : F) ≠ 0 := by
    simpa using (show ((p*s-q*u : ℤ) : F) ≠ 0 from Int.cast_ne_zero.mpr z)
  have meet : Y(p,q) ⊓ Y(u,s) = I := (pencil_distinct h g (left.map (Int.castRingHom F))
    (right.map (Int.castRingHom F)) neq).2
  have lower : e (m.gcd n) ≤ e m := by
    unfold e
    rw [← meet]
    exact divisor_increases hm (Nat.gcd_dvd_left _ _) _ _
  have both : e (m.gcd n) + e (m.lcm n) = e m + e n := by
    unfold e
    rw [← meet]
    exact excess_gcd_lcm hm hn _ _
  have cap : e (m.lcm n) ≤ Real.log n * r + L := high p q u s left right z _
  rw [abs_le]
  constructor
  · linarith only [contact _ (Nat.gcd_dvd_right m n),lower,le_abs_self K,abs_nonneg L]
  linarith only [both,cap,bound (m.gcd n),contact n (dvd_refl n),le_abs_self K,le_abs_self L]

end JetGeometry
