import HighDigits

/-!
# Add a digit with the same low residue

Acuteness forces each new period to be orthogonal to the
previous sum. The splitting identity keeps that sum
orthogonal to the residue. After addition of the residue,
the period can be replaced by the information in the high
digit. This replacement works at all scales up to one.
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

theorem orthogonal_digit (v : V)
    {R T : SampleSpace → Unit → ZMod (v.p ^ 1)} (hr : Uniform R) (hu : Uniform T)
    {I J : Finset Site} (le : I ⊆ J) (low : R.FactorsThrough (pattern I))
    (high : T.FactorsThrough (pattern J)) (fresh : Independent T (pattern I))
    {a : ℝ} (ha : 0 < a) :
    ∃ y : X, IsCentered y ∧ DependsOnVar y (pattern J) ∧ ‖y‖ ^ 2 = Real.log v.p ∧
      (∀ u : X, IsCentered u → IsFinitelySupported u → 0 ≤ ⟪u,y⟫) ∧
      (∀ t : ℝ≥0, (t:ℝ) ≤ a → v.pairing.SamePairing (t • y) (t • info X R)) ∧
      ∀ z : X, IsCentered z → DependsOnVar z (pattern I) → ⟪info X R,z⟫ = 0 →
        ⟪z,y⟫ = 0 ∧ (∀ r : ℝ≥0, ⟪info X R,z ∔ r • y⟫ = 0) ∧
        ∀ r : ℝ≥0, r ≤ 1 → z ∔ r • y ∔ info X R = z ∔ info X R ∔ r • info X T := by
  have ind : Independent T R := fresh.mono .rfl low
  obtain ⟨full,ny,sum,zero,same⟩ := digit_over_residue X v hr hu ind ha
  let C := SplittingHoms.intCoordinates F Unit
  let B := boxRep C.basis (q := v.p ^ 1)
  let W := B ∘ R + (v.p ^ 1) • (B ∘ T)
  let y := X.digitPoint (fun _ => window 1 a (v.p * a)) (C ∘ W)
  have cy : IsCentered y := by unfold y; infer_instance
  have reads : W.FactorsThrough (pattern J) := by
    intro ω τ agree
    simp only [W,Pi.add_apply,Pi.smul_apply,comp_apply,low.pattern_mono le agree,high agree]
  have dy : DependsOnVar y (pattern J) := dependsOnVar_digitPoint_comp.mono reads
  have acute (u : X) (_ : IsCentered u) (fin : IsFinitelySupported u) :
      0 ≤ ⟪u,y⟫ := full.inner_digitPoint_nonneg fin
  refine ⟨y,cy,dy,ny,acute,same,?_⟩
  intro z cz hz orth
  have dx : DependsOnVar (info X R) (pattern I) := dependsOnVar_info.mono low
  have eq : y ∔ info X R = info X T ∔ info X R := sum
  have meet : ⟪z,info X R ∔ y⟫ = 0 := by
    rw [coneAdd_comm,eq,CatZeroCone.inner_comm]
    exact (fresh.inner_coneAdd_left dependsOnVar_info dx hz).trans orth
  have old : ⟪z,info X R⟫ = 0 := (CatZeroCone.inner_comm ..).trans orth
  have sep : ⟪z,y⟫ = 0 := by
    have bound := inner_add_inner_le z (info X R) y
    rw [meet,old,zero_add] at bound
    exact bound.antisymm (acute z cz ⟨I,hz⟩)
  have split : Splits (info X R) y z := .of_le (by simp only [meet,old,sep,add_zero,le_refl])
  have shift (r : ℝ≥0) : Splits z (r • y) (info X R) := by
    simpa only [one_smul] using split.rotate.symm.smul_pair 1 r
  refine ⟨sep,?_,?_⟩
  · intro r
    simpa only [Splits,CatZeroCone.inner_smul_right,orth,show ⟪info X R,y⟫ = 0 from zero,
      mul_zero,add_zero] using shift r
  intro r small
  have dt : DependsOnVar (r • info X T) T := dependsOnVar_info.nnreal_smul r
  rw [(shift r).coneAdd_assoc,scale_completions eq small,
    ← (fresh.splits dt hz dx).symm.coneAdd_assoc,fresh.symm.coneAdd_right_comm hz dt dx]

end JetGeometry
