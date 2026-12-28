import OrthogonalDigit

/-!
# The reference sum uses only the high digits

The sequence of information points is fixed before the
choice of periods. If the initial point has height zero,
all the partial sums have height zero.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry EntropyCone Function LatticeBox DigitProfile
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)

theorem high_sequence (v : V)
    {R : (SampleSpace → Unit → ZMod (v.p ^ 1))} {z : X} [IsCentered z]
    {I : ℕ → Finset Site} {T : ℕ → SampleSpace → Unit → ZMod (v.p ^ 1)}
    (mono : Monotone I) (hz : DependsOnVar z (pattern (I 0)))
    (fresh : ∀ i, R.FactorsThrough (pattern (I i)) ∧ Uniform (T i) ∧
      Independent (T i) (pattern (I i)) ∧ (T i).FactorsThrough (pattern (I (i+1))))
    (r : ℕ → ℝ≥0) :
    ∃ g : ℕ → X, g 0 = z ∧
      (∀ i, IsCentered (g i) ∧ (HeightLE z 0 → HeightLE (g i) 0)) ∧
      (∀ i, dist (g i) (g (i+1)) = (r i : ℝ) * Real.sqrt (Real.log v.p)) ∧
      ∀ i, g (i+1) ∔ info X R = g i ∔ info X R ∔ r i • info X (T i) := by
  let g : ℕ → X := Nat.rec (motive := fun _ => X) z fun i u => u ∔ r i • info X (T i)
  have add (i : ℕ) : g (i+1) = g i ∔ r i • info X (T i) := rfl
  have valid (i : ℕ) : IsCentered (g i) ∧ DependsOnVar (g i) (pattern (I i)) ∧
      (HeightLE z 0 → HeightLE (g i) 0) := by
    induction i with
    | zero => exact ⟨inferInstanceAs (IsCentered z),hz,id⟩
    | succ i ih =>
      obtain ⟨cg,dg,free⟩ := ih
      have dt : DependsOnVar (info X (T i)) (pattern (I (i+1))) :=
        dependsOnVar_info.mono (fresh i).2.2.2
      rw [add]
      refine ⟨inferInstance, (dg.mono (.pattern_mono .rfl (mono (Nat.le_succ i)))).coneAdd
        (dt.nnreal_smul _),?_⟩
      intro h
      simpa using (free h).coneAdd ((heightLE_info_zero (X := X) (T i)).smul (r i))
  refine ⟨g,rfl,fun i => ⟨(valid i).1,(valid i).2.2⟩,?_,?_⟩
  · intro i
    have sq : ‖info X (T i)‖ ^ 2 = Real.log v.p := by
      simpa [Nat.card_fun] using ((fresh i).2.1.norm_info_sq (X := X))
    rw [add,dist_self_coneAdd,CatZeroCone.norm_smul,← sq,Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
  intro i
  have cg := (valid i).1
  rw [add]
  exact (fresh i).2.2.1.symm.coneAdd_right_comm (valid i).2.1
    (dependsOnVar_info.nnreal_smul (r i)) (dependsOnVar_info.mono (fresh i).1)

end JetGeometry
