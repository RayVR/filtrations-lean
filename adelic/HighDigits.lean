import DigitResidue

/-!
# A fixed sequence of independent high digits

Each new high digit is independent of the sites used by
all previous ones and the prescribed residue. The choice
does not involve any depths or thresholds.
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

theorem high_digits {α : Type} [Finite α] [Nonempty α]
    {R : SampleSpace → α} (hr : Uniform R) {z : X} (hz : IsFinitelySupported z) :
    ∃ (I : ℕ → Finset Site) (T : ℕ → SampleSpace → α), Monotone I ∧
      DependsOnVar z (pattern (I 0)) ∧
      ∀ i, R.FactorsThrough (pattern (I i)) ∧ Uniform (T i) ∧
        Independent (T i) (pattern (I i)) ∧ (T i).FactorsThrough (pattern (I (i+1))) := by
  obtain ⟨L,hL⟩ := hz
  obtain ⟨K,hK⟩ := hr.dependsOnFinite
  have step (D : Finset Site) :
      ∃ (E : SampleSpace → α) (J : Finset Site),
        D ⊆ J ∧ Uniform E ∧ Independent E (pattern D) ∧ E.FactorsThrough (pattern J) := by
    obtain ⟨E,unif,ind⟩ := (dependsOnFinite_pattern D).exists_uniform_independent α
    obtain ⟨J,hJ⟩ := unif.dependsOnFinite
    exact ⟨E,D ∪ J,Finset.subset_union_left,unif,ind,hJ.pattern_mono Finset.subset_union_right⟩
  choose E next inc ok using step
  let I : ℕ → Finset Site := Nat.rec (motive := fun _ => Finset Site) (K ∪ L) fun _ D => next D
  have mono : Monotone I := monotone_nat_of_le_succ fun i => inc (I i)
  refine ⟨I,fun i => E (I i),mono,hL.mono (.pattern_mono .rfl Finset.subset_union_right),?_⟩
  intro i
  exact ⟨hK.pattern_mono ((show K ⊆ I 0 from Finset.subset_union_left).trans
    (mono (Nat.zero_le i))),ok (I i)⟩

theorem scale_completions {x y u : X} (same : y ∔ x = u ∔ x) {r : ℝ≥0} (le : r ≤ 1) :
    r • y ∔ x = r • u ∔ x := by
  have eq := congrArg (fun w : X => r • w) same
  simp only [smul_coneAdd] at eq
  have add := congrArg (fun w : X => w ∔ (1-r) • x) eq
  simpa only [coneAdd_smul_coneAdd_smul,add_tsub_cancel_of_le le,one_smul] using add

end JetGeometry
