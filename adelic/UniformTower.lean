import QuotientFrame

/-!
# Coherent choices of uniform residues

For nested finite quotients of an abelian group choose all
residues on the same sample space. The construction uses a
permutation to make each new variable agree with the old
one modulo the larger subgroup.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Observations
variable {Λ : Type} [AddCommGroup Λ]
  {H J N : AddSubgroup Λ} {u : SampleSpace → Λ}

theorem some_residue (H : AddSubgroup Λ) [H.FiniteIndex] :
    ∃ v : SampleSpace → Λ, Uniform (residue H v) := by
  obtain ⟨_,_,x,hx,_⟩ := exists_uniform_ker_eq_ker_pattern (Λ ⧸ H) ∅
  let f := surjInv (QuotientAddGroup.mk'_surjective H)
  have eq : residue H (f ∘ x) = x :=
    funext fun ω => surjInv_eq (QuotientAddGroup.mk'_surjective H) (x ω)
  exact ⟨f ∘ x,by rwa [eq]⟩

theorem coherent_lift [J.FiniteIndex] (le : J ≤ H) (h : Uniform (residue H u)) :
    ∃ v : SampleSpace → Λ, Uniform (residue J v) ∧ residue H v = residue H u := by
  obtain ⟨w,hw⟩ := some_residue J
  obtain ⟨g,eq⟩ := (residue_mono le hw).exists_smul_eq h
  exact ⟨g • w,hw.smul g,eq⟩

theorem agree_at (le : J ≤ H) {v : SampleSpace → Λ}
    (eq : residue J u = residue J v) : residue H u = residue H v := by
  funext ω
  exact (residue_eq ..).mpr (le ((residue_eq ..).mp (congrFun eq ω)))

theorem tower (D : ℕ → AddSubgroup Λ) (nested : Antitone D)
    (finite : ∀ n, (D n).FiniteIndex) :
    ∃ s : ℕ → SampleSpace → Λ, (∀ n, Uniform (residue (D n) (s n))) ∧
      ∀ n m, n ≤ m → residue (D n) (s m) = residue (D n) (s n) := by
  let E := fun n => {x : SampleSpace → Λ // Uniform (residue (D n) x)}
  have step (n : ℕ) (x : E n) : ∃ y : E (n+1), residue (D n) y.val = residue (D n) x.val := by
    obtain ⟨v,h,e⟩ := coherent_lift (nested (Nat.le_succ n)) x.property
    exact ⟨⟨v,h⟩,e⟩
  obtain ⟨a,ha⟩ := some_residue (D 0)
  let f : ∀ n, E n := Nat.rec (motive := E) ⟨a,ha⟩ fun n x => (step n x).choose
  refine ⟨fun n => (f n).val,fun n => (f n).property,?_⟩
  intro n m le
  induction le with
  | refl => rfl
  | @step m le ih =>
      have eq : residue (D m) (f (m+1)).val = residue (D m) (f m).val :=
        (step m (f m)).choose_spec
      exact (agree_at (nested le) eq).trans ih

end HeightGeometry.Observations
