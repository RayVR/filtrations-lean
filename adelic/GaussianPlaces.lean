import GaussianResidues

/-!
# Lift each residue map from the Gaussian integers

Hensel's lemma for X²+1 gives a map with the prescribed residue.
The two choices of residue below match the commuting pair.
-/
noncomputable section
open Polynomial PadicInt

namespace ArithmeticLine.Gaussian

local notation "O" => GaussianInt

theorem lift_residue {p : ℕ} [Fact p.Prime] (σ : O →+* ZMod p)
    (simple : 2*σ Zsqrtd.sqrtd ≠ 0) :
    ∃ ι : O →+* ℤ_[p], toZMod.comp ι = σ := by
  obtain ⟨a,ha⟩ := ZMod.ringHom_surjective (toZMod (p := p)) (σ Zsqrtd.sqrtd)
  have sq : (σ Zsqrtd.sqrtd)^2 = -1 := by
    rw [pow_two,← map_mul,Zsqrtd.dmuld,map_intCast]
    norm_num
  let P : ℤ_[p][X] := X^2+1
  have small : ‖P.aeval a‖ < 1 := by
    rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,
      ← ker_toZMod,RingHom.mem_ker]
    simp [P,ha,sq]
  have unit : ‖(derivative P).aeval a‖ = 1 := by
    rw [← PadicInt.isUnit_iff,← IsLocalRing.notMem_maximalIdeal,← ker_toZMod,RingHom.mem_ker]
    simpa [P,derivative_X_sq,ha,one_add_one_eq_two,map_ofNat] using simple
  obtain ⟨i,root,close,_⟩ := hensels_lemma (F := P) (a := a) (by rw [unit,one_pow]; exact small)
  have id : i*i = ((-1:ℤ):ℤ_[p]) := by
    simpa [pow_two] using eq_neg_of_add_eq_zero_left (show i^2+1 = 0 by simpa [P] using root)
  rw [unit,norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,
    ← ker_toZMod,RingHom.mem_ker,map_sub,ha,sub_eq_zero] at close
  refine ⟨Zsqrtd.lift ⟨i,id⟩,?_⟩
  apply Zsqrtd.lift.symm.injective
  apply Subtype.ext
  change toZMod (Zsqrtd.lift ⟨i,id⟩ (Zsqrtd.sqrtd : O)) = σ Zsqrtd.sqrtd
  simpa [Zsqrtd.lift_apply_apply] using close

end ArithmeticLine.Gaussian
