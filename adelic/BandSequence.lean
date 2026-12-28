import CutSequence
import BandSlice

/-!
# Independent bands of prescribed widths

The cuts belong to one copy of the model. Every subspace
from the other copy respects every cut. Removing a band
leaves a definable complement that contains all other bands.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)
open MetricLattice CompleteMetricLattice
local notation "L" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 0))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "F₀(" w "," b ")" => (RealFiltration.step (GaussianModel.filtration X.toGaussianModel w) b)
local notation "parts(" S "," P "," Q ")" => (S ⊓ P ⊔ S ⊓ Q)
variable {C D : X.M.Sub Unit} {w : PartitionProfile} {b : ℝ}
local notation "P(" t ")" => (Reduction.app (Hom.toReduction L) F₀(w,t))
local notation "width(" t ")" => (dim (Reduction.app (Hom.toReduction R) C ⊓ P(t)) - dim (Reduction.app (Hom.toReduction R) (C ⊓ D) ⊓ P(t)))

theorem independent_bands (pos : 0 < b) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (budget : ∀ n, ∑ i ∈ Finset.range n, a i < width(b)) :
    ∃ E G : ℕ → X.M.Sub Unit, (∀ i, IsDefinableFrom X.steps (E i)) ∧
      (∀ i, IsDefinableFrom X.steps (G i)) ∧ (∀ i, IsCompl (E i) (G i)) ∧
      (∀ i j, i ≠ j → E j ≤ G i) ∧ (∀ i, E i ≤ P(b)) ∧
      (∀ (S : X.M.Sub Unit) i, (R).app S = parts((R).app S,E i,G i)) ∧
      ∀ i, dim ((R).app C ⊓ E i) - dim ((R).app (C ⊓ D) ⊓ E i) = a i := by
  obtain ⟨t,hp,mono_t,eq⟩ := cut_sequence X pos a ha budget
  obtain ⟨v,opp⟩ := profile_opposite X.toGaussianModel w
  let U (i : ℕ) := P(t i)
  let V (i : ℕ) := (L).app F₀(v,-t i)
  have both (i : ℕ) : IsCompl (U i) (V i) ∧
      ∀ S : X.M.Sub Unit, (R).app S = parts((R).app S,U i,V i) :=
    copy_split X _ _ X.inner_copy_filtration opp (pos.trans_le (hp i))
  have anti : Antitone U := fun _ _ le =>
    (L).isLax.monotone ((X.filtration w).antitone_step (mono_t le))
  have mono : Monotone V := fun _ _ le =>
    (L).isLax.monotone ((X.filtration v).antitone_step (neg_le_neg (mono_t le)))
  have mem (x : PartitionProfile) (s : ℝ) : IsDefinableFrom X.steps ((L).app F₀(x,s)) :=
    .of_mem (X.smul_mem_steps _ _ ⟨(x,s),rfl⟩)
  let E := fun i => U i ⊓ V (i+1)
  let G := fun i => V i ⊔ U (i+1)
  have check (i : ℕ) := anti (Nat.le_succ i)
  refine ⟨E,G,fun i => (mem w (t i)).inf (mem v (-t (i+1))),
    fun i => (mem v (-t i)).sup (mem w (t (i+1))),
    fun i => band_compl (both i).1 (both (i+1)).1 (check i),?_,
    fun i => inf_le_left.trans ((L).isLax.monotone ((X.filtration w).antitone_step (hp i))),
    fun S i => band_split (check i) ((both i).2 S) ((both (i+1)).2 S),?_⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with left | right
    · exact le_sup_of_le_right (inf_le_left.trans (anti left))
    exact le_sup_of_le_left (inf_le_right.trans (mono right))
  intro i
  unfold E
  rw [band_rank (both (i+1)).1 (check i) ((both (i+1)).2 C),
    band_rank (both (i+1)).1 (check i) ((both (i+1)).2 (C ⊓ D))]
  unfold U
  linarith only [eq i]

end JetGeometry
