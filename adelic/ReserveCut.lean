import BandSequence

/-!
# A positive interval outside the observed part

A cut at half the original width leaves positive width
on each side. The opposite step supplies a complement
to the space that contains all subsequent bands.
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

variable {A C D : X.M.Sub Unit} {w : PartitionProfile} {b : ℝ}
local notation "P(" t ")" => (Reduction.app (Hom.toReduction L) F₀(w,t))
local notation "width(" t ")" =>
  (dim (Reduction.app (Hom.toReduction R) C ⊓ P(t)) -
    dim (Reduction.app (Hom.toReduction R) (C ⊓ D) ⊓ P(t)))

theorem reserve_cut (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
    (hd : IsDefinableFrom X.steps D) (h : IsCompl A D) (g : IsCompl A C)
    (pos : 0 < b) (hit : 0 < width(b)) :
    ∃ t : ℝ, 0 < t ∧ 0 < width(t) ∧ IsDefinableFrom X.steps P(t) ∧
    ∃ E₀ A₀ C₀ D₀ : X.M.Sub Unit,
      IsDefinableFrom X.steps E₀ ∧ IsCompl E₀ P(t) ∧
      IsDefinableFrom X.steps A₀ ∧ IsDefinableFrom X.steps C₀ ∧
      IsDefinableFrom X.steps D₀ ∧ IsCompl A₀ D₀ ∧ IsCompl A₀ C₀ ∧ C₀ ⊔ D₀ ≤ E₀ ∧
      0 < dim C₀ - dim (C₀ ⊓ D₀) := by
  obtain ⟨t,gt,eq⟩ := width_level X pos (half_pos hit) (half_lt_self hit).le
  obtain ⟨u,opp⟩ := profile_opposite X.toGaussianModel w
  obtain ⟨sep,split⟩ := copy_split X _ _ X.inner_copy_filtration opp (pos.trans_le gt)
  let E := (L).app F₀(u,-t)
  have rev (S : X.M.Sub Unit) : (R).app S = parts((R).app S,E,P(t)) :=
    (split S).trans (sup_comm _ _)
  have he : IsDefinableFrom X.steps E := .of_mem (X.smul_mem_steps _ _ ⟨(u,-t),rfl⟩)
  have hp : IsDefinableFrom X.steps P(t) := .of_mem (X.smul_mem_steps _ _ ⟨(w,t),rfl⟩)
  have defn {S : X.M.Sub Unit} (hs : IsDefinableFrom X.steps S) :
      IsDefinableFrom X.steps ((R).app S ⊓ E) := (hs.app _ (X.smul_mem_steps _)).inf he
  refine ⟨t,pos.trans_le gt,eq.symm ▸ half_pos hit,hp,E,(R).app A ⊓ E ⊔ P(t),
    (R).app C ⊓ E,(R).app D ⊓ E,he,sep.symm,(defn ha).sup hp,defn hc,defn hd,
    restricted_compl sep.symm (copied_complement X (Symmetry.copy 1) h) (rev A) (rev D),
    restricted_compl sep.symm (copied_complement X (Symmetry.copy 1) g) (rev A) (rev C),
    sup_le inf_le_right inf_le_right,?_⟩
  have bound : width(b) ≤ dim ((R).app C) - dim ((R).app (C ⊓ D)) := by
    have inc : (R).app (C ⊓ D) ≤ (R).app C := (R).isLax.monotone inf_le_left
    simpa using restricted_rank_mono inc (le_top (a := P(b)))
  have same : (R).app C ⊓ E ⊓ ((R).app D ⊓ E) = (R).app (C ⊓ D) ⊓ E := by
    rw [Hom.app_inf,inf_inf_inf_comm,inf_idem]
  rw [same]
  linarith only [split_rank sep.symm (rev C),split_rank sep.symm (rev (C ⊓ D)),bound,eq,hit]

end JetGeometry
