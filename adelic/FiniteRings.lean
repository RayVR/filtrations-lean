import FramePull
import ResidueLattice
import IntegralHeight

/-!
# Reduction modulo the factorials

Every nonzero ideal contains the kernel at every large
enough level. Thus the index at a finite level eventually
equals the absolute norm of the ideal.
-/

noncomputable section
open Filter Topology Module NumberField Function Set
namespace HeightGeometry.Coordinates
variable {L : Type} [Field L] [NumberField L]

def congruence (L : Type) [Field L] [NumberField L] (n : ℕ) : Ideal (𝓞 L) :=
  Ideal.span {(n.factorial : 𝓞 L)}

abbrev Residues (L : Type) [Field L] [NumberField L] (n : ℕ) :=
  (𝓞 L) ⧸ congruence L n

def reduce (L : Type) [Field L] [NumberField L] (n : ℕ) : 𝓞 L →+* Residues L n :=
  Ideal.Quotient.mk (congruence L n)

theorem residue_finite (n : ℕ) : Finite (Residues L n) := by
  apply Ideal.finiteQuotientOfFreeOfNeBot
  rw [ne_eq,congruence,Ideal.span_singleton_eq_bot]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'

theorem reduce_surjective (n : ℕ) : Surjective (reduce L n) := Ideal.Quotient.mk_surjective

theorem kernel_le {I : Ideal (𝓞 L)} (hi : I ≠ ⊥)
    {n : ℕ} (hn : Ideal.absNorm I ≤ n) : RingHom.ker (reduce L n) ≤ I := by
  have pos : 0 < Ideal.absNorm I :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)
  have dv := Nat.dvd_factorial pos hn
  rw [Ideal.absNorm_eq_index] at dv
  have h : n.factorial • (1 : 𝓞 L) ∈ I.toAddSubgroup :=
    Observations.index_kills dv (Observations.mem_multiples.mpr ⟨1,rfl⟩)
  rw [reduce,Ideal.mk_ker,congruence,Ideal.span_singleton_le_iff_mem]
  simpa using h

theorem eventual_values {I : Ideal (𝓞 L)} (hi : I ≠ ⊥) :
    ∀ᶠ n : ℕ in atTop,
      ((values (I.map (reduce L n))).comap (three (reduce L n))).index = Ideal.absNorm I := by
  filter_upwards [eventually_ge_atTop (Ideal.absNorm I)] with n hn
  rw [pull_values _ (reduce_surjective n),sup_eq_left.mpr (kernel_le hi hn),
    index_values,Ideal.absNorm_eq_index]

end HeightGeometry.Coordinates
