import New.Lift.FullNorm.Rules

/-!
# Marked weights from one vector of full norm

Take arbitrary digit profiles on one sample. If their sum has
full norm, their Harder–Narasimhan filtration is constant.
The locations of the marks play no role in this formula.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile Discrete
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I κ : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  [Fintype I] [Fintype κ] {a : I → κ → DigitProfile} {V : SampleSpace → κ → 𝓞 F}

/-- Add the profiles before taking the digit point. The factor m
can be arbitrarily large even if the norm condition is only known
for the unscaled sum. -/
theorem common_profiles (ν : I ↪ OnePoint F) (m : ℝ≥0)
    (full : A.HasFullNorm (∑ i, a i) V) :
    hnFiltration ν (fun i => m • A.digitPoint (a i) V) =
      const (m • A.digitPoint (∑ i, a i) V) := by
  classical
  let x := fun i => A.digitPoint (a i) V
  let z := fun (S : Finset I) i => if i ∈ S then m • x i else 0
  have step (S : Finset I) (h : A.HasFullNorm (∑ i ∈ S, a i) V) :
      hnFiltration ν (z S) = const (m • A.digitPoint (∑ i ∈ S, a i) V) := by
    induction S using Finset.cons_induction with
    | empty =>
      simpa [z,A.digitPoint_zero] using
        hnFiltration_smul_eq_const_sum_smul ν (fun _ => 0) (0 : A)
    | cons i S hi ih =>
      rw [Finset.sum_cons] at h ⊢
      have prev := h.of_le (show (∑ j ∈ S, a j) ≤ a i + ∑ j ∈ S, a j by simp)
      have sharp : ⟪m • A.digitPoint (∑ j ∈ S, a j) V, x i⟫ = ∑ j, ⟪z S j,x i⟫ := by
        have right : a i ≤ a i + ∑ j ∈ S, a j := by simp
        rw [CatZeroCone.inner_smul_left,h.inner_digitPoint_of_le (by simp) right,
          profileInner_sum_left prev.isCompactlySupported,Finset.mul_sum]
        have terms (j : I) : ⟪z S j,x i⟫ =
            if j ∈ S then (m : ℝ)*profileInner (a j) (a i) else 0 := by
          by_cases hj : j ∈ S
          · have le : a j ≤ ∑ l ∈ S, a l := Finset.single_le_sum (fun _ _ => zero_le) hj
            simp only [z,x,ite_eq_left hj, CatZeroCone.inner_smul_left,
              h.inner_digitPoint_of_le (le.trans (by simp)) right]
          simp [z,hj]
        simp_rw [terms]
        rw [Finset.sum_ite_mem,Finset.univ_inter]
      let add := fun j => if i = j then m else (0 : ℝ≥0)
      have change := hnFiltration_coneAdd_smul_eq_const ν (ih prev) sharp.le add
      have weights : z (Finset.cons i S hi) = fun j => z S j ∔ add j • x i := by
        funext j
        by_cases eq : i = j
        · subst j
          simp [z,hi,add]
        simp [z,add,eq,Ne.symm eq]
      have total : ∑ j, add j = m := by simp [add]
      rw [weights,change,total,h.digitPoint_add,smul_coneAdd,coneAdd_comm]
  simpa [z,x] using step Finset.univ full

/-- Repeat each profile the same number of times at different
marks. The total profile still needs the norm condition only once. -/
theorem repeated_profiles {J : Type} [Fintype J] [Nonempty J] (ν : J × I ↪ OnePoint F)
    (full : A.HasFullNorm (∑ i, a i) V) :
    hnFiltration ν (fun j => A.digitPoint (a j.2) V) =
      const ((Fintype.card J : ℝ≥0) • A.digitPoint (∑ i, a i) V) := by
  let m := (Fintype.card J : ℝ≥0)
  have nz : m ≠ 0 := by unfold m; positivity
  let c (j : J × I) := m⁻¹ • a j.2
  have total : ∑ j, c j = ∑ i, a i := by
    rw [Fintype.sum_prod_type]
    simp only [c,← Finset.smul_sum,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ≥0]
    exact inv_smul_smul₀ nz (∑ i, a i)
  have h := common_profiles ν m (a := c) (by rw [total]; exact full : A.HasFullNorm _ V)
  rw [total] at h
  simpa only [c,A.digitPoint_smul,smul_inv_smul₀ nz] using h

end JetGeometry
