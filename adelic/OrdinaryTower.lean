import CoverStep

/-!
# Normalized Frobenius lifts at every finite order

At an ordinary parameter there is one solution of the double
cover equation at each power of p. The solutions agree under
every reduction. Unlike a critically fixed map, a lift at the
third order can have a nonzero derivative at the branch point.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

variable {S : Type} [CommRing S] {e : R} {u : K} {σ : R →+* K}
  {ρ : S →+* K} {τ : R →+* S}

namespace CoverLift
variable [Fact p.Prime]

private theorem ideal_step (m : ℕ) (τ : ZMod (p^(m+2)) →+* ZMod (p^(m+1)))
    (σ : ZMod (p^(m+2)) →+* ZMod p) :
    let e := ((p^(m+1) : ℕ) : ZMod (p^(m+2)))
    (∀ x, τ x = 0 ↔ e ∣ x) ∧ (∀ x, e*x = 0 ↔ σ x = 0) ∧ e^2 = 0 := by
  intro e
  have hp := (Fact.out : p.Prime).ne_zero
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · constructor
    · rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff]
      exact fun h => map_dvd (Nat.castRingHom _) h
    rintro ⟨a,rfl⟩
    have h : τ e = 0 := by rw [show e = _ from rfl,map_natCast,ZMod.natCast_eq_zero_iff]
    rw [map_mul,h,zero_mul]
  · unfold e
    rw [← ZMod.natCast_zmod_val x,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
      map_natCast,ZMod.natCast_eq_zero_iff]
    conv_lhs => lhs; rw [pow_succ p (m+1)]
    exact mul_dvd_mul_iff_left (pow_ne_zero _ hp)
  unfold e
  rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,← pow_mul]
  exact pow_dvd_pow _ (by omega)

/-- The normalized equation has exactly one solution at every power p^(n+1)
when the Legendre Hasse invariant is nonzero. -/
theorem ordinary_tower (eq : p = 2*s+1) {a : ZMod p}
    (nz : a ≠ 0) (no : a ≠ 1) (ordinary : hasse s a ≠ 0)
    (n : ℕ) (σ : ZMod (p^(n+1)) →+* ZMod p) :
    ∃ x : CoverLift σ p s a, ∀ y : CoverLift σ p s a, y = x := by
  induction n with
  | zero =>
    revert σ
    rw [Nat.zero_add,pow_one]
    intro σ
    have e : σ = RingHom.id _ := Subsingleton.elim _ _
    subst σ
    refine ⟨initial eq (ZMod.pow_card a),fun y => ?_⟩
    apply CoverLift.ext
    · simpa only [Polynomial.map_id,initial] using y.lower
    · simpa only [Polynomial.map_id,initial] using y.denominator
    · simpa only [Polynomial.map_id,initial] using y.ordinate
    exact y.section_eq
  | succ m ih =>
    let τ := ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m+1))) (ZMod (p^(m+1)))
    let ρ := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p)
    have agree : ρ.comp τ = σ := Subsingleton.elim _ _
    obtain ⟨x,uniq⟩ := ih ρ
    obtain ⟨ideal,ker,sq⟩ := ideal_step m τ σ
    obtain ⟨y,hy⟩ := reduce_surjective eq nz no (ZMod.pow_card a) ordinary agree
      (ZMod.ringHom_surjective τ) (ZMod.ringHom_surjective σ) ideal ker sq x
    refine ⟨y,fun w => ?_⟩
    exact reduce_injective eq nz no (ZMod.pow_card a) ordinary agree ideal ker sq
      ((uniq (w.reduce τ ρ agree)).trans hy.symm)

end CoverLift
end ArithmeticLine.Legendre
