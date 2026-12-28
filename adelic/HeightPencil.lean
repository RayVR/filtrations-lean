import CenteredHeight

/-!
# A logarithmic bound for observations at rational points

Choose integral coordinates for the observation. The dilation
clears the denominators of the fixed marks and the observation
at once. Its cost depends on both coordinates through a single
upper bound for their houses.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}

open OnePoint
open scoped House

private theorem pencil_dilation [DecidableEq F] (ν : I ↪ OnePoint F) :
    ∃ N : ℝ≥0, 1 ≤ N ∧ ∀ (s : F) (u w : 𝓞 F) (H : ℝ≥0),
      (w : F) ≠ 0 → (w : F) * s = (u : F) → ‖u‖₊ ≤ H → ‖w‖₊ ≤ H →
      ∃ (γ : GL (Fin 2) F) (b : I → OnePoint (𝓞 F)) (a : 𝓞 F),
        γ • (s : OnePoint F) = ((a : F) : OnePoint F) ∧
        (∀ i, γ • ν i = OnePoint.map (algebraMap (𝓞 F) F) (b i)) ∧
        ∀ v : Option I, ‖(v.elim (.some a) b).elim 0 id‖₊ ≤ N*H := by
  classical
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 F)⁰
    (fun i => (ν i).elim 0 id)
  have nd : (d.val : F) ≠ 0 := fun e =>
    nonZeroDivisors.ne_zero d.property (RingOfIntegers.coe_injective
      (e.trans (map_zero (algebraMap (𝓞 F) F)).symm))
  choose y hy using h
  let N := max 1 (max ‖d.val‖₊ (Finset.univ.sup fun i => ‖y i‖₊))
  have dn : ‖d.val‖₊ ≤ N := le_max_of_le_right (le_max_left ..)
  have yn (i) : ‖y i‖₊ ≤ N :=
    le_max_of_le_right (le_max_of_le_right (Finset.le_sup (f := fun i => ‖y i‖₊)
      (Finset.mem_univ i)))
  refine ⟨N,le_max_left ..,?_⟩
  intro s u w H nw eq hu hw
  let γ : GL (Fin 2) F := .mkOfDetNeZero !![(d.val : F) * (w : F),0;0,1]
    (by simp [Matrix.det_fin_two,nd,nw])
  have rep (i : I) : ∃ b : OnePoint (𝓞 F),
      γ • ν i = OnePoint.map (algebraMap (𝓞 F) F) b ∧ ‖b.elim 0 id‖₊ ≤ N*H := by
    have yi := hy i
    cases e : ν i with
    | infty => exact ⟨∞,by simp [γ,OnePoint.smul_infty_eq_ite],by simp⟩
    | coe x =>
      refine ⟨↑(y i*w),?_,(nnNorm_mul_le ..).trans (mul_le_mul (yn i) hw zero_le zero_le)⟩
      rw [e] at yi
      have yy : (y i : F) = d.val * x := by simpa [Algebra.smul_def] using yi
      simp [γ,OnePoint.smul_some_eq_ite,yy,mul_right_comm]
  choose b integral le using rep
  refine ⟨γ,b,d.val*u,?_,integral,?_⟩
  · simp [γ,OnePoint.smul_some_eq_ite,mul_assoc,eq]
  rintro (_|i)
  · exact (nnNorm_mul_le ..).trans (mul_le_mul dn hu zero_le zero_le)
  exact le i

/-- The constant is independent of the choice of integral
coordinates. The observation must avoid the original marks. -/
theorem height_pencil (ν : I ↪ OnePoint F) {z : I → A}
    (hz : ∀ i, ∃ d, HeightLE (z i) d) (c : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : F) (u w : 𝓞 F) (H : ℝ≥0),
      (s : OnePoint F) ∉ Set.range ν →
      (w : F) ≠ 0 → (w : F) * s = (u : F) → 1 ≤ H → ‖u‖₊ ≤ H → ‖w‖₊ ≤ H →
        HeightLE ((c • hnFiltration ν z).fibre s) (C * (1 + Real.log H)) := by
  classical
  obtain ⟨N,one,rep⟩ := pencil_dilation ν
  choose d hd using hz
  let B := ∑ i, d i
  let R := 4 * ((Fintype.card I:ℝ)+1)^2 * (∑ i, ‖z i‖)^2
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast one
  have hn' : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith only [hn])
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => by
    simpa using (lipschitzHeight_nonneg (x := z i)).trans (hd i 0)
  have hr : 0 ≤ R := by unfold R; positivity
  let K := B + R * Real.log (2 * N) + R
  refine ⟨c * K,by unfold K; positivity,?_⟩
  intro s u w H off nw eq big hu hw
  obtain ⟨γ,b,a,val,integral,le⟩ := rep s u w H nw eq hu hw
  let μ : I ↪ OnePoint F := ⟨fun i => γ • ν i,(MulAction.injective γ).comp ν.injective⟩
  have ha : ((a : F) : OnePoint F) ∉ Set.range μ := by
    rintro ⟨i,hi⟩
    exact off ⟨i,MulAction.injective γ (hi.trans val.symm)⟩
  have int (i) : μ i = OnePoint.map (algebraMap (𝓞 F) F) (b i) := integral i
  rw [fibre_smul,fibre_hnFiltration_mobius μ z (s : OnePoint F) γ (ν' := ν) (fun _ => rfl),val,
    mul_assoc (c : ℝ)]
  suffices h : HeightLE ((hnFiltration μ z).fibre (a : F)) (K * (1+Real.log H)) by
    simpa only [mul_zero] using h.smul c
  intro Λ
  rw [mul_zero,add_zero]
  have bnd : (∑ i, lipschitzHeight Λ (z i)) ≤ B :=
    Finset.sum_le_sum fun i _ => by simpa using hd i Λ
  have hH : 1 ≤ (H : ℝ) := by exact_mod_cast big
  have log : 0 ≤ Real.log H := Real.log_nonneg hH
  have old := lipschitzHeight_fibre_hnFiltration_le (Λ := Λ) int ha
    (one_le_mul_of_one_le_of_one_le one big) le (z := z) le_rfl le_rfl
  refine old.trans ?_
  rw [NNReal.coe_mul,← mul_assoc,Real.log_mul (by positivity) (by positivity)]
  have gap : 0 ≤ (B+R*Real.log (2*N)) * Real.log H := by positivity
  unfold K R at *
  linarith only [bnd,hr,gap]

end JetGeometry
