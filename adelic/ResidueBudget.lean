import TwoPoles

/-!
# The obstruction to specialization of the fibres

Compare evaluation followed by reduction with reduction followed
by evaluation. The total squared error at distinct residues has
one bound from the loss of degree. Conversely, two tight tests
bound the degree loss by changes of two inner products.
-/

noncomputable section
open NumberField IsDedekindDomain Filter ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {T : OnePoint (𝓞 F) → A → ℝ → Prop} {Ω : LimitBundleFiltration A}
  {u v : A} {b c d : ℝ} {p q : OnePoint (𝓞 F)}

variable (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "redΩ" => (𝔭.redBundleFiltration Ω)

/-- Different lifts may be chosen in the different residue classes.
The bound applies to the sum, with no factor for the number of
classes tested. -/
theorem residue_budget {I : Type} [Fintype I] {s : I → OnePoint (𝓞 F)}
    {x : I → A} {w : I → ℝ≥0}
    (h : Ω.MeetsConditions T d)
    (apart : Function.Injective fun i => (s i).map 𝔭.toResidue)
    (norm : ∀ i, ‖x i‖ = ‖Ω‖)
    (test : ∀ i, T (s i) (w i • x i) (w i * ‖Ω‖^2)) :
    ∑ i, (w i : ℝ) * dist (𝔭.red (x i)) ((redΩ).fibre ((s i).map 𝔭.toResidue))^2 ≤
      2 * (d - (redΩ).degree) := by
  let ν (i) := (s i).map 𝔭.toResidue
  let a (i) := (w i : ℝ)*‖Ω‖^2
  let b' (i) := localParabolicDegree (ν i) (𝔭.red (w i • x i)) redΩ
  have total : ∑ i, a i - d ≤ ∑ i, b' i - (redΩ).degree :=
    (h.sum_sub_le test (.of_comp apart)).trans
      (𝔭.parabolicDegree_le_redBundleFiltration h.finite apart _).2
  have step (i) : (w i : ℝ) * dist (𝔭.red (x i)) ((redΩ).fibre (ν i))^2 ≤
      2 * (a i - b' i) := by
    have prod : b' i ≤ w i * ⟪𝔭.red (x i),(redΩ).fibre (ν i)⟫ := by
      unfold b'
      refine (localParabolicDegree_le_inner_fibre ..).trans_eq ?_
      rw [𝔭.red_smul,CatZeroCone.inner_smul_right,inner_comm]
    have le : ‖(redΩ).fibre (ν i)‖ ≤ ‖Ω‖ :=
      (norm_fibre_le ..).trans_eq (𝔭.norm_redBundleFiltration Ω)
    have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (CatZeroCone.norm_nonneg _) le 2)
      (w i).coe_nonneg
    unfold a
    rw [dist_sq_eq,𝔭.norm_red,norm]
    linarith
  refine (Finset.sum_le_sum fun i _ => step i).trans ?_
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  linarith

/-- A test of positive weight commutes with specialization if
the degree of the reduction reaches the entire allowance. -/
theorem specializes {t : ℝ≥0} (pos : 0 < t) (h : Ω.MeetsConditions T d)
    (kept : d ≤ (redΩ).degree) (norm : ‖u‖ = ‖Ω‖)
    (test : T p (t • u) (t * ‖Ω‖^2)) :
    (redΩ).fibre (p.map 𝔭.toResidue) = 𝔭.red u := by
  have bound := residue_budget 𝔭 (s := fun _ : Unit => p) (w := fun _ => t) (x := fun _ => u)
    h (Function.injective_of_subsingleton _) (fun _ => norm) (fun _ => test)
  simp only [Fintype.sum_unique] at bound
  have nonpos := bound.trans (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr kept))
  have eq := nonpos_of_mul_nonpos_right nonpos (by exact_mod_cast pos : (0 : ℝ) < t)
  simpa [eq_comm] using eq

/-- Two tight tests with distinct residues give an upper bound
on degree loss. Each term on the right is nonnegative. -/
theorem loss_at_two_poles (h : Ω.MeetsConditions T d)
    (ne : p.map 𝔭.toResidue ≠ q.map 𝔭.toResidue)
    (left : T p u b) (right : T q v c)
    (tight : d + ⟪Ω,const u⟫ ≤ b) (tight' : d + ⟪Ω,const v⟫ ≤ c) :
    d - (redΩ).degree ≤
      (⟪redΩ,const (𝔭.red u)⟫ - ⟪Ω,const u⟫) +
      (⟪redΩ,const (𝔭.red v)⟫ - ⟪Ω,const v⟫) := by
  let r : Option Unit → OnePoint (𝓞 F) := (·.elim p fun _ => q)
  let z : Option Unit → A := (·.elim u fun _ => v)
  let a : Option Unit → ℝ := (·.elim b fun _ => c)
  have inj : Function.Injective fun i => (r i).map 𝔭.toResidue := by
    rintro (_|i) (_|j) e <;> simp_all [r,Ne.symm ne]
  have hit : ∀ i, T (r i) (z i) (a i) := Option.rec left fun _ => right
  obtain ⟨finite,kept⟩ := 𝔭.parabolicDegree_le_redBundleFiltration h.finite inj z
  have bound := (h.sum_sub_le hit (.of_comp inj)).trans kept
  have le : ∑ i, a i - d ≤ ∑ i, (⟪redΩ,const (𝔭.red (z i))⟫ + (redΩ).degree) - (redΩ).degree :=
    bound.trans (sub_le_sub (Finset.sum_le_sum fun i _ =>
      finite.localParabolicDegree_le _ _) le_rfl)
  simp [a,z] at le
  linarith

end JetGeometry
