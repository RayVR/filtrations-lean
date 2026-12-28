import PrimeCube

/-!
# A line map at p = 5

The rational map (X^5−5X^3)/(1−5X²) has the four required
contacts at every power of five. The denominator is a unit
on the affine chart. On the double cover y² = X³−X a compatible
ordinate exists modulo 25 and fails modulo 125.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

local notation "N" => (X^5-5*X^3)
local notation "D" => (1-5*X^2)

/-- The line map itself retains all three finite contacts at every level. -/
theorem five_line (n : ℕ) :
    ∃ G : (ZMod (5^(n+1)))[X], D*G = N ∧
      X^3 ∣ G ∧ (X-1)^3 ∣ G-1 ∧ (X+1)^3 ∣ G+1 := by
  have nil : IsNilpotent ((5:ZMod (5^(n+1)))) := by
    have eq : ((5:ℕ):ZMod (5^(n+1)))^(n+1) = 0 := by
      rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact ⟨n+1,by simpa using eq⟩
  have h : IsNilpotent (5*X^2 : (ZMod (5^(n+1)))[X]) := by
    obtain ⟨m,hm⟩ := nil.map C
    refine ⟨m,?_⟩
    rw [map_ofNat] at hm
    rw [mul_pow,hm,zero_mul]
  have unit := h.isUnit_one_sub
  obtain ⟨G,e⟩ := isUnit_iff_forall_dvd.mp unit N
  refine ⟨G,e.symm,unit.dvd_mul_left.mp ?_,unit.dvd_mul_left.mp ?_,unit.dvd_mul_left.mp ?_⟩
  · rw [← e]
    exact ⟨X^2-5,by ring⟩
  · rw [mul_sub,← e]
    exact ⟨X^2+3*X+1,by ring⟩
  rw [mul_add,← e]
  exact ⟨X^2-3*X+1,by ring⟩

/-- In the ring modulo 25 the affine map is a polynomial of degree at most
seven and reduces to the fifth power. -/
theorem five_reduction (σ : ZMod 25 →+* ZMod 5) {G : (ZMod 25)[X]} (h : D*G = N) :
    G = (1+5*X^2)*N ∧ G.natDegree ≤ 7 ∧ G.map σ = X^5 := by
  have sq : (5:(ZMod 25)[X])^2 = 0 := by
    have z : (5 : ZMod 25)^2 = 0 := by decide
    simpa only [map_pow,map_zero,map_ofNat] using congrArg C z
  have inv : ((1+5*X^2)*D : (ZMod 25)[X]) = 1 := by
    linear_combination -(X^4) * sq
  have form : G = (1+5*X^2)*N := by rw [← h,← mul_assoc,inv,one_mul]
  have zero : (5:(ZMod 5)[X]) = 0 := by
    simpa only [map_zero,map_ofNat] using congrArg C (show (5:ZMod 5) = 0 by decide)
  refine ⟨form,?_,?_⟩
  · rw [form]
    compute_degree!
  rw [form]
  simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_X,
    Polynomial.map_pow,Polynomial.map_one,Polynomial.map_ofNat,zero,zero_mul,add_zero,sub_zero,
    one_mul]

/-- On the same affine model, the line map has a compatible Frobenius
ordinate modulo 25. No choice of the ordinate works modulo 125. -/
theorem five_curve :
    let τ := ZMod.castHom (by decide : 25 ∣ 125) (ZMod 25)
    let σ := ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)
    ∃ G : (ZMod 125)[X], D*G = N ∧
      X^3 ∣ G ∧ (X-1)^3 ∣ G-1 ∧ (X+1)^3 ∣ G+1 ∧
      (∃ T : (ZMod 25)[X], T.map σ = (X^3-X)^2 ∧
        (G.map τ)^3-G.map τ = (X^3-X)*T^2) ∧
      ¬∃ T : (ZMod 125)[X], (T.map τ).map σ = (X^3-X)^2 ∧ G^3-G = (X^3-X)*T^2 := by
  intro τ σ
  have no : (-1:ZMod 5) ≠ 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨G,h,a,b,c⟩ := five_line 2
  change (ZMod 125)[X] at G
  have r : D * G.map τ = N := by
    simpa only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_pow,Polynomial.map_one,Polynomial.map_ofNat] using
      congrArg (Polynomial.map τ) h
  obtain ⟨_,degree,red⟩ := five_reduction σ r
  have low : X^3 ∣ G.map τ := by simpa using Polynomial.map_dvd τ a
  have one : (X-1)^3 ∣ G.map τ - 1 := by simpa using Polynomial.map_dvd τ b
  have neg : (X+1)^3 ∣ G.map τ + 1 := by simpa using Polynomial.map_dvd τ c
  have leg (R : Type) [CommRing R] :
      (X * (X-1) * (X+1) : R[X]) = X^3-X := by ring
  have lift := cover_iff (p := 5) (s := 2) (by decide) σ (z := -1) (G := G.map τ)
    (by simp) (by simpa using no) red
  simp only [map_neg,map_one,sub_neg_eq_add,leg,sub_comp,pow_comp,X_comp] at lift
  refine ⟨G,h,a,b,c,lift.mp ⟨low,one,neg⟩,?_⟩
  rintro ⟨T,ord,curve⟩
  have bad := prime_cube (p := 5) (s := 2) (by decide) τ σ (z := -1)
    (by simp) (by simpa using no) (G := G) (T := T) red degree
  simp only [map_neg,map_one,sub_neg_eq_add,leg,sub_comp,pow_comp,X_comp] at bad
  exact bad ord curve ((pow_dvd_pow X (by decide : 2 ≤ 3)).trans a)

end ArithmeticLine.Legendre
