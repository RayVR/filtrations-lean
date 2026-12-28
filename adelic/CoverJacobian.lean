import CoverKernel

/-!
# The Jacobian at ordinary Frobenius

The leading coefficient of N is fixed to one. The remaining
coefficients of N, D, T and the moving fourth section have
dimensions p, p, 2p−1 and 1. The equation has 4p coefficients.
The trivial kernel therefore suffices for arbitrary corrections.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

local notation "slope" n:max z:max =>
  (X^n*(X^n-1)+(X^n-C z)*(2*X^n-1))
local notation "Jat" p:max s:max u:max A:max B:max J:max v:max =>
  coverDerivative (X^p) 1 ((L u)^s) u A B J v

variable {u v : K} {A B J : K[X]}

open Module

private theorem short {m : ℕ} (pos : 0 < m) (f : K[X]) :
    f ∈ degreeLT K m ↔ f.natDegree < m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [degreeLT_succ_eq_degreeLE,mem_degreeLE,← natDegree_le_iff_degree_le,Nat.lt_succ_iff]

private theorem dimension (K : Type) [Field K] (m : ℕ) :
    finrank K (degreeLT K m) = m := by
  rw [(degreeLTEquiv K m).finrank_eq,finrank_pi,Fintype.card_fin]

local notation "Args" => (degreeLT K p × degreeLT K p × degreeLT K (2*p-1) × K)

/-- The square system has a correction for every polynomial error in
the permitted range. -/
theorem cover_surjective [Fact p.Prime] [CharP K p]
    (eq : p = 2*s+1) (nz : u ≠ 0) (no : u ≠ 1)
    (fixed : u^p = u) (ord : hasse s u ≠ 0)
    {W : K[X]} (size : W.natDegree < 4*p) :
    ∃ (A B J : K[X]) (v : K), A.natDegree < p ∧ B.natDegree < p ∧ J.natDegree ≤ 2*p-2 ∧
      Jat p s u A B J v = W := by
  have pos : 0 < p := by omega
  have pos' : 0 < 2*p-1 := by omega
  have pos'' : 0 < 4*p := by omega
  have low (f : degreeLT K p) := (short pos _).mp f.property
  have high (f : degreeLT K (2*p-1)) : f.val.natDegree ≤ 2*p-2 := by
    have h := (short pos' _).mp f.property
    omega
  let f : Args →ₗ[K] degreeLT K (4*p) :=
    { toFun := fun t => ⟨Jat p s u t.1.val t.2.1.val t.2.2.1.val t.2.2.2,
        (short pos'' _).mpr (derivative_degree eq u _ (low _) (low _) (high _))⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,coverDerivative,map_add]
        ring
      map_smul' := by
        intro r a
        apply Subtype.ext
        simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
          RingHom.id_apply,smul_eq_mul,smul_eq_C_mul,coverDerivative,map_mul]
        ring }
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b,j,v⟩ h
    have vanish : Jat p s u a.val b.val j.val v = 0 :=
      congrArg (fun x : degreeLT K (4*p) => x.val) h
    obtain ⟨ha,hb,hj,hv⟩ := cover_kernel eq nz no fixed ord (low _) (low _) (high _) vanish
    exact Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) (Prod.ext (Subtype.ext hj) hv))
  have dim : finrank K Args = finrank K (degreeLT K (4*p)) := by
    rw [finrank_prod,finrank_prod,finrank_prod,dimension,dimension,dimension,finrank_self]
    omega
  have all := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  obtain ⟨⟨a,b,j,v⟩,h⟩ := all ⟨W,(short pos'' _).mpr size⟩
  exact ⟨_,_,_,v,low a,low b,high j,congrArg (fun x : degreeLT K (4*p) => x.val) h⟩

end ArithmeticLine.Legendre
