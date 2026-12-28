import FourSlopes
import PadicCoefficients

/-!
# The integral p-adic cover

The ordinary tower defines one polynomial identity over the
p-adic integers. Uniqueness at all positive orders gives both
the compatibility of the coefficients and uniqueness of their limit.
-/
noncomputable section
open Polynomial PadicInt

namespace ArithmeticLine.Legendre.CoverLift

variable {p s n : ℕ} [Fact p.Prime] {a : ZMod p}

local notation "R" n:max => ZMod (p^(n+1))
local notation "Z" => ℤ_[p]
local notation "pr" i:max => (toZModPow (p := p) (i+1))
local notation "step" i:max =>
  (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (i+1))) (ZMod (p^(i+1))))
local notation "red" i:max =>
  (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero i)) (ZMod p))

/-- The unique solutions over all finite rings assemble to a
solution of the same normalized equation over the p-adic integers. -/
theorem padic_exists (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1)
    (ordinary : hasse s a ≠ 0) :
    Nonempty (CoverLift (toZMod (p := p)) p s a) := by
  have system (i : ℕ) := ordinary_tower eq nz no ordinary i (red i)
  choose x uniq using system
  have compatible (i : ℕ) :
      (x (i+1)).reduce (step i) (red i) (Subsingleton.elim _ _) = x i := uniq i _
  obtain ⟨A,sa,ha⟩ := lift_polynomial (fun i => (x i).A)
    (fun i => congrArg CoverLift.A (compatible i)) (fun i => Nat.le_sub_one_of_lt (x i).num)
  obtain ⟨D,sd,hd⟩ := lift_polynomial (fun i => (x i).D)
    (fun i => congrArg CoverLift.D (compatible i)) (fun i => Nat.le_sub_one_of_lt (x i).den)
  obtain ⟨T,st,ht⟩ := lift_polynomial (fun i => (x i).T)
    (fun i => congrArg CoverLift.T (compatible i)) (fun i => (x i).ord)
  obtain ⟨z,hz⟩ := lift_values (fun i => (x i).z) (fun i => congrArg CoverLift.z (compatible i))
  refine ⟨⟨A,D,T,z,by omega,by omega,st,?_,?_,?_,?_,?_⟩⟩
  · rw [← residue_agrees 0,← map_map,ha,(x 0).lower]
  · rw [← residue_agrees 0,← map_map,hd,(x 0).denominator]
  · rw [← residue_agrees 0,← map_map,ht,(x 0).ordinate]
  · rw [← residue_agrees 0,RingHom.comp_apply,hz,(x 0).section_eq]
  apply all_coefficients
  intro i
  rw [equation_map,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
    ha,hd,ht,hz,Polynomial.map_zero]
  exact (x i).equation

/-- The ordinary condition is necessary and sufficient. No two distinct
solutions have the given residue data. -/
theorem padic_classification (eq : p = 2*s+1) (nz : a ≠ 0) (no : a ≠ 1) :
    let C := CoverLift (toZMod (p := p)) p s a
    (Nonempty C ↔ hasse s a ≠ 0) ∧ Subsingleton C := by
  have need (x : CoverLift (toZMod (p := p)) p s a) : hasse s a ≠ 0 :=
    ordinary_of_square eq nz no (x.reduce (pr 1) (red 1) (residue_agrees 1))
  refine ⟨⟨fun ⟨x⟩ => need x,padic_exists eq nz no⟩,⟨fun x y => ?_⟩⟩
  have same (i : ℕ) :
      x.reduce (pr i) (red i) (residue_agrees i) = y.reduce (pr i) (red i) (residue_agrees i) := by
    obtain ⟨_,h⟩ := ordinary_tower eq nz no (need x) i (red i)
    exact (h _).trans (h _).symm
  apply CoverLift.ext
  · exact all_coefficients fun i => congrArg CoverLift.A (same i)
  · exact all_coefficients fun i => congrArg CoverLift.D (same i)
  · exact all_coefficients fun i => congrArg CoverLift.T (same i)
  exact all_levels fun i => congrArg CoverLift.z (same i)

end ArithmeticLine.Legendre.CoverLift
