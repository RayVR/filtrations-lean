import RamificationJets

/-!
# Reflection of the parabolic condition

For integer weights, the m orders from m j to m j + m - 1
require the same step at the target. The first occurrence of
each input coefficient has a nonzero multiplier. Induction on
the order therefore recovers all required input conditions.
-/

noncomputable section
open Polynomial ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration
open MvPolynomial (bind₁)
open scoped OnePoint NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] {M : RankModule K} {e m : ℕ}
  {φ : RationalMap K} {s : OnePoint K}

private theorem grouped_step {z : M.Filtration} {R : ℕ} (hz : z.HasIntegerJumps R)
    (i : Fin m) (j : ℕ) :
    ((m : ℝ≥0) • z).step ((m : ℝ) * R - ((m*j + (i : ℕ) : ℕ) : ℝ)) = z.step (R - j) := by
  have pos : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have nz : (m : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  rw [step_smul nz,NNReal.coe_natCast,← hz.step_ceil]
  have ceil : ⌈((m : ℝ) * R - ((m*j + (i : ℕ) : ℕ) : ℝ)) / m⌉ = (R : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨(lt_div_iff₀ pos).mpr (by linarith only [show (i : ℝ) < m by exact_mod_cast i.isLt]),
      (div_le_iff₀ pos).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) i.val])⟩
  rw [ceil]
  push_cast
  rfl

private theorem digits_order {p q : Σ _ : Fin m, Fin e}
    (ne : q ≠ p) (le : m*q.2 + (q.1 : ℕ) ≤ m*p.2 + (p.1 : ℕ)) :
    m*q.2 + (q.1 : ℕ) < m*p.2 + (p.1 : ℕ) ∧ q.2 ≤ p.2 := by
  have right : q.2 ≤ p.2 := by
    by_contra! gt
    have h := Nat.mul_le_mul_left m (show p.2.val+1 ≤ q.2.val from gt)
    rw [Nat.mul_succ] at h
    omega
  refine ⟨le.lt_of_ne ?_,right⟩
  intro same
  have eq := congrArg (· % m) same
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt q.1.isLt,Nat.mod_eq_of_lt p.1.isLt] at eq
  have equal : q.2.val = p.2.val := Nat.eq_of_mul_eq_mul_left
    (Nat.zero_lt_of_lt p.1.isLt) (by omega)
  exact ne (Sigma.ext (Fin.ext eq) (heq_of_eq (Fin.ext equal)))

/-- The pulled section meets the condition at level mR only if
each of the m original sections meets the condition at R. -/
theorem ramified_step {z : M.Filtration} {R : ℕ} (hz : z.HasIntegerJumps R)
    (exactOrder : φ.multiplicity s (φ s) = m) :
    ((jetFiltration s _ ((m : ℝ≥0) • z)).step (m * (R : ℝ))).comap
      (ramifiedMatrix φ s m e) ≤
    Sub.pi (Equiv.refl (Σ _ : Fin m, Fin e))
      (fun _ => (jetFiltration (φ s) e z).step R) := by
  classical
  intro x hx
  obtain ⟨w,unit,expansion⟩ := ramified_jets exactOrder x
  let order := fun p : Σ _ : Fin m, Fin e => m*p.2 + (p.1 : ℕ)
  let jet := fun p : Σ _ : Fin m, Fin e => moduleJet (φ s) (fun j => x ⟨p.1,j⟩) p.2
  let S := fun j : ℕ => (z.step ((R : ℝ)-j)).toSubmodule
  have each : ∀ k (p : Σ _ : Fin m, Fin e), order p = k → jet p ∈ S p.2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p eq
      have high := mem_step_jetFiltration.mp (Sub.mem_comap.mp hx) (order p)
      rw [expansion] at high
      unfold order at high
      rw [grouped_step hz] at high
      let term := fun q => (X^(order q) * w q).coeff (order p) • jet q
      change (∑ q, term q) ∈ S p.2 at high
      have lower : (∑ q ∈ Finset.univ.erase p, term q) ∈ S p.2 := by
        refine sum_mem fun q hq => ?_
        by_cases le : order q ≤ order p
        · obtain ⟨lt,step⟩ := digits_order (Finset.mem_erase.mp hq).1 le
          have prev := ih (order q) (eq ▸ lt) q rfl
          exact Submodule.smul_mem _ _ (z.antitone_step
            (by gcongr; exact step : (R : ℝ) - p.2 ≤ (R : ℝ) - q.2) prev)
        simp [term,coeff_X_pow_mul',le]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),Submodule.add_mem_iff_right _ lower]
        at high
      simpa only [term,coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self,
        Submodule.smul_mem_iff _ (unit p)] using high
  refine Sub.mem_pi.mpr fun i => mem_step_jetFiltration.mpr fun j => ?_
  by_cases lt : j < e
  · exact each _ ⟨i,⟨j,lt⟩⟩ rfl
  simp [moduleJet,jetRow_eq_zero (le_of_not_gt lt)]

end JetGeometry
