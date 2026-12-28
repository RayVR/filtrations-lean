import DivisorContact
import DivisorDiamond
import SplitBoxGap

/-!
# The complete profile of a moving complement

The pairing at m, less its generic intersection term, is
the width times log gcd(m,n) up to a uniform additive error.
Contact gives the lower bound. The upper bound at the lcm
costs at most the height of the moving subspace. Contact at
n uses up that cost.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
  {A C D S : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)


section
variable {K : Type} [Field K] {M : RankModule K} {A C D : M.Sub Unit}
  (h : IsCompl A D) {t : K} (ht : t ≠ 0)

theorem splitScale_anchor : (splitScale h t ht).app D = D := by
  symm
  apply MetricLattice.eq_of_le_of_val_le
  · intro x hx
    exact (splitScale_mem h ht).mpr ⟨0,zero_mem _,x,hx,by simpa,by simp⟩
  exact (Reduction.dim_app _ _).le

theorem splitScale_meet : dim ((splitScale h t ht).app C ⊓ D) = dim (C ⊓ D) := by
  have eq := (splitScale h t ht).app_inf C D
  rw [splitScale_anchor h ht] at eq
  rw [← eq,Reduction.dim_app]

end

include ha hc hd h g in
theorem split_divisor_error :
    ∃ E : ℝ, ∀ (n : ℕ) (hn : 0 < n) (m : ℕ), 0 < m →
    let Y := (splitScale h (n : F) (Nat.cast_ne_zero.mpr hn.ne')).app C
    |(X.pairing m).pair (indicator Y) (indicator D) - Real.log m * dim (Y ⊓ D) -
      Real.log (m.gcd n) * (dim C - dim (C ⊓ D))| ≤ E := by
  obtain ⟨B,hit⟩ := sum_divisor_contact ha hc hd h g
  obtain ⟨K,pay⟩ := split_upper ha hc hd h
  obtain ⟨L,cap⟩ := divisor_ceiling hd
  refine ⟨|B| + |K| + |L|,?_⟩
  intro n hn m hm Y
  let r := dim C - dim (C ⊓ D)
  let e := fun j : ℕ => (X.pairing j).pair (indicator Y) (indicator D) -
    Real.log j * dim (Y ⊓ D)
  have nz : (n:F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have meet : dim (Y ⊓ D) = dim (C ⊓ D) := splitScale_meet h nz
  have contact (j : ℕ) (dvd : j ∣ n) : Real.log j * r ≤ e j + B := by
    unfold e r
    rw [meet]
    linarith only [hit n nz j dvd]
  have bound (j : ℕ) : e j ≤ Real.log j * r := by
    have high : (X.pairing j).pair (indicator Y) (indicator D) ≤ Real.log j * dim Y := by
      simpa using indicator_left_bound (X.pairing j) Y D
    rw [show dim Y = dim C from Reduction.dim_app _ _] at high
    unfold e r
    rw [meet]
    linarith only [high]
  obtain ⟨defined,upper⟩ := pay n hn
  have all : e (m.lcm n) ≤ Real.log n * r + K + L := by
    unfold e r
    linarith only [upper,cap (m.lcm n) Y defined]
  have lower : e (m.gcd n) ≤ e m := divisor_increases hm (Nat.gcd_dvd_left _ _) Y D
  have both : e (m.gcd n) + e (m.lcm n) = e m + e n := excess_gcd_lcm hm hn Y D
  change |e m - Real.log (m.gcd n) * r| ≤ _
  rw [abs_le]
  constructor
  · linarith only [contact _ (Nat.gcd_dvd_right m n),lower,le_abs_self B,abs_nonneg K,abs_nonneg L]
  linarith only [both,all,bound (m.gcd n),contact n (dvd_refl n),
    le_abs_self B,le_abs_self K,le_abs_self L]

end JetGeometry
