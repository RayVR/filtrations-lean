import SplitInterval

/-!
# Every subspace of one copy splits at the steps of the other

There is no restriction on the subspace. The pair of
opposite profiles gives complementary spaces at every
nonzero level.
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

theorem copy_split (σ τ : Symmetry)
    (orth : ∀ u w : PartitionProfile, ⟪σ • X.filtration u,τ • X.filtration w⟫ = 0)
    {u v : PartitionProfile} (opp : IsOpposite (X.filtration u) (X.filtration v))
    {b : ℝ} (pos : 0 < b) :
    let P := (X.action σ).app F₀(u,b)
    let Q := (X.action σ).app F₀(v,-b)
    IsCompl P Q ∧ ∀ S : X.M.Sub Unit,
      (X.action τ).app S = parts((X.action τ).app S,P,Q) := by
  intro P Q
  have c := step_complement X opp.symm pos.ne'
  have h : IsCompl Q P := copied_complement X σ c
  refine ⟨h.symm,fun S => ?_⟩
  rw [sup_comm]
  exact split_of_double h (fixed_opposite X σ τ orth pos.ne' opp.symm c 2 (by norm_num) S)

theorem moved_split {u v : PartitionProfile} (opp : IsOpposite (X.filtration u) (X.filtration v))
    {b : ℝ} (pos : 0 < b) (σ : Symmetry) :
    let P := (L).app ((X.action σ).app F₀(u,b))
    let Q := (L).app ((X.action σ).app F₀(v,-b))
    IsCompl P Q ∧ ∀ S : X.M.Sub Unit, (R).app S = parts((R).app S,P,Q) := by
  have moved : IsOpposite (X.filtration (σ • u)) (X.filtration (σ • v)) := by
    rw [IsOpposite,← X.symmetry_smul_filtration,← X.symmetry_smul_filtration,
      ← group_smul_coneAdd,show X.filtration u ∔ X.filtration v = 0 from opp,group_smul_zero]
  have got := copy_split X _ _ X.inner_copy_filtration moved pos
  rw [← X.symmetry_smul_filtration,← X.symmetry_smul_filtration] at got
  exact got

theorem reverse_split {u v : PartitionProfile} (opp : IsOpposite (X.filtration u) (X.filtration v))
    {b : ℝ} (pos : 0 < b) :
    let P := (R).app F₀(u,b)
    let Q := (R).app F₀(v,-b)
    IsCompl P Q ∧ ∀ S : X.M.Sub Unit, (L).app S = parts((L).app S,P,Q) :=
  copy_split X (Symmetry.copy 1) (Symmetry.copy 0)
    (fun u w => by rw [CatZeroCone.inner_comm,X.inner_copy_filtration]) opp pos

end JetGeometry
