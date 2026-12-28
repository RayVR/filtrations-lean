import HighSequence

/-!
# A sequence of full periods with the same low digit

At each step the new period is orthogonal to the current
sum. It has nonnegative inner product with every previous
period. Thus each later sum retains the lower bound from
every earlier test, up to that test's prescribed depth.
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

theorem choose_periods (v : V)
    {R : (SampleSpace → Unit → ZMod (v.p ^ 1))} (hr : Uniform R) {z : X} [IsCentered z]
    {I : ℕ → Finset Site} {T : ℕ → SampleSpace → Unit → ZMod (v.p ^ 1)}
    (mono : Monotone I) (hz : DependsOnVar z (pattern (I 0)))
    (fresh : ∀ i, R.FactorsThrough (pattern (I i)) ∧ Uniform (T i) ∧
      Independent (T i) (pattern (I i)) ∧ (T i).FactorsThrough (pattern (I (i+1))))
    (orth : ⟪info X R,z⟫ = 0) {r : ℕ → ℝ≥0} (small : ∀ i, r i ≤ 1)
    {g : ℕ → X} (init : g 0 = z)
    (step : ∀ i, g (i+1) ∔ info X R = g i ∔ info X R ∔ r i • info X (T i))
    {A : ℕ → ℝ} (pos : ∀ i, 0 < A i) :
    ∃ f y : ℕ → X, f 0 = z ∧ (∀ i, f i ∔ info X R = g i ∔ info X R) ∧
      (∀ i, IsCentered (f i) ∧ IsFinitelySupported (f i) ∧ ⟪info X R,f i⟫ = 0) ∧
      (∀ i, f (i+1) = f i ∔ r i • y i) ∧
      ∀ i, IsCentered (y i) ∧ IsFinitelySupported (y i) ∧ ‖y i‖ ^ 2 = Real.log v.p ∧
        ⟪f i,y i⟫ = 0 ∧
        (∀ u : X, IsCentered u → IsFinitelySupported u → 0 ≤ ⟪u,y i⟫) ∧
        ∀ t : ℝ≥0, (t:ℝ) ≤ A i → v.pairing.SamePairing (t • y i) (t • info X R) := by
  have obtainDigit (i : ℕ) := orthogonal_digit (X := X) v hr (fresh i).2.1
    (mono (Nat.le_succ i)) (fresh i).1 (fresh i).2.2.2 (fresh i).2.2.1 (pos i)
  choose y cy dy ny acute action add using obtainDigit
  let f : ℕ → X := Nat.rec (motive := fun _ => X) z fun i u => u ∔ r i • y i
  have more (i : ℕ) : f (i+1) = f i ∔ r i • y i := rfl
  have valid (i : ℕ) : IsCentered (f i) ∧ DependsOnVar (f i) (pattern (I i)) ∧
      ⟪info X R,f i⟫ = 0 ∧ f i ∔ info X R = g i ∔ info X R := by
    induction i with
    | zero => exact ⟨inferInstanceAs (IsCentered z),hz,orth,by rw [init]; rfl⟩
    | succ i ih =>
      obtain ⟨center,dep,zero,eq⟩ := ih
      obtain ⟨_,keep,replace⟩ := add i (f i) center dep zero
      have c := cy i
      rw [more]
      refine ⟨inferInstance,
        (dep.mono (.pattern_mono .rfl (mono (Nat.le_succ i)))).coneAdd
          ((dy i).nnreal_smul (r i)), keep _,?_⟩
      rw [replace _ (small i),eq,step]
  refine ⟨f,y,rfl,fun i => (valid i).2.2.2,?_,more,?_⟩
  · intro i
    obtain ⟨center,dep,zero,_⟩ := valid i
    exact ⟨center,⟨_,dep⟩,zero⟩
  intro i
  obtain ⟨center,dep,zero,_⟩ := valid i
  exact ⟨cy i,⟨_,dy i⟩,ny i,(add i (f i) center dep zero).1,acute i,action i⟩

theorem period_sequence (v : V)
    {R : (SampleSpace → Unit → ZMod (v.p ^ 1))} (hr : Uniform R) {z : X} [IsCentered z]
    {I : ℕ → Finset Site} {T : ℕ → SampleSpace → Unit → ZMod (v.p ^ 1)}
    (mono : Monotone I) (hz : DependsOnVar z (pattern (I 0)))
    (fresh : ∀ i, R.FactorsThrough (pattern (I i)) ∧ Uniform (T i) ∧
      Independent (T i) (pattern (I i)) ∧ (T i).FactorsThrough (pattern (I (i+1))))
    (orth : ⟪info X R,z⟫ = 0) {r : ℕ → ℝ≥0} (small : ∀ i, r i ≤ 1)
    {g : ℕ → X} (init : g 0 = z)
    (step : ∀ i, g (i+1) ∔ info X R = g i ∔ info X R ∔ r i • info X (T i))
    {A : ℕ → ℝ} (pos : ∀ i, 0 < A i) :
    ∃ f : ℕ → X, f 0 = z ∧ (∀ i, f i ∔ info X R = g i ∔ info X R) ∧
      (∀ i, IsCentered (f i) ∧ IsFinitelySupported (f i) ∧ ⟪info X R,f i⟫ = 0) ∧
      (∀ i, dist (f i) (f (i+1)) = (r i : ℝ) * Real.sqrt (Real.log v.p)) ∧
      (∀ i, ‖f (i+1)‖ ^ 2 = ‖f i‖ ^ 2 + (r i : ℝ) ^ 2 * Real.log v.p) ∧
      ∀ i j, i < j → ∀ t : ℝ≥0, (t:ℝ) ≤ A i →
        v.normalizedLogNorm * ((r i : ℝ) * Real.log v.p) * t ≤
          contact v (f j) (info X R) t := by
  obtain ⟨f,y,start,eq,valid,add,h⟩ :=
    choose_periods v hr mono hz fresh orth small init step pos
  have ny (i) := (h i).2.2.1
  have perpendicular (i) := (h i).2.2.2.1
  refine ⟨f,start,eq,valid,?_,?_,?_⟩
  · intro i
    rw [add,dist_self_coneAdd,CatZeroCone.norm_smul,← ny i,
      Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
  · intro i
    rw [add,norm_coneAdd_sq,CatZeroCone.norm_smul,mul_pow,ny,
      CatZeroCone.inner_smul_right,show ⟪f i,y i⟫ = 0 from perpendicular i]
    ring
  intro i j earlier t le
  let u := y i
  have grows : Monotone fun k => ⟪u,f k⟫ := by
    apply monotone_nat_of_le_succ
    intro k
    have h : 0 ≤ ⟪u,y k⟫ := (h k).2.2.2.2.1 u (h i).1 (h i).2.1
    rw [add]
    exact (le_add_of_nonneg_right (show 0 ≤ ⟪u,r k • y k⟫ from by
      rw [CatZeroCone.inner_smul_right]
      exact mul_nonneg (r k).coe_nonneg h)).trans (inner_add_inner_le ..)
  have base : (r i : ℝ) * Real.log v.p ≤ ⟪u,f (i+1)⟫ := by
    have before : ⟪u,f i⟫ = 0 :=
      (CatZeroCone.inner_comm ..).trans (perpendicular i)
    have low := inner_add_inner_le u (f i) (r i • u)
    rw [before,zero_add,CatZeroCone.inner_smul_right,CatZeroCone.inner_self,
      show ‖u‖ ^ 2 = _ from ny i] at low
    rw [add]
    exact low
  have bound : (r i : ℝ) * Real.log v.p ≤ ⟪f j,u⟫ :=
    (base.trans (grows earlier)).trans_eq (CatZeroCone.inner_comm ..)
  have zero : ⟪f j,info X R⟫ = 0 :=
    (CatZeroCone.inner_comm ..).trans (valid j).2.2
  rw [contact,← (h i).2.2.2.2.2 t le,CatZeroCone.inner_smul_right,zero,mul_zero,sub_zero,
    mul_assoc,mul_comm _ (t:ℝ)]
  apply mul_le_mul_of_nonneg_left _ v.normalizedLogNorm_pos.le
  have low := v.pairing.inner_le_pairing (f j) (t • u)
  rw [CatZeroCone.inner_smul_right] at low
  exact (mul_le_mul_of_nonneg_left bound t.coe_nonneg).trans low

end JetGeometry
