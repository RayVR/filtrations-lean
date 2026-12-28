import BinaryOpposites
import SplitAction
import SplitBoxGap

/-!
# A split that fixes every filtration in the other copy

The two copies of the Gaussian profiles have zero mutual
inner products. An opposite pair in the first copy therefore
splits every profile in the second. Definability and continuity
extend this to all filtrations in the second copy.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)

local notation "L" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 0))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))

omit [NumberField F] in
theorem splitScale_graded {M : RankModule F} {A D Z : M.Sub Unit} (h : IsCompl A D)
    {t : F} (ht : t ≠ 0) (hs : Z ≤ Z ⊓ A ⊔ Z ⊓ D) :
    (splitScale h t ht).app Z = Z := by
  symm
  apply MetricLattice.eq_of_le_of_val_le
  · intro x hx
    obtain ⟨a,ha,d,hd,rfl⟩ := Sub.mem_sup.mp (hs hx)
    obtain ⟨az,aa⟩ := Sub.mem_inf.mp ha
    obtain ⟨dz,dd⟩ := Sub.mem_inf.mp hd
    refine (splitScale_mem h ht).mpr ⟨_,subspace_smul t⁻¹ aa,_,dd,
      add_mem (subspace_smul t⁻¹ az) dz,?_⟩
    rw [smul_inv_smul₀ ht]
  exact (Reduction.dim_app _ _).le

local notation "action(" σ ")" => (GaussianModel.action X.toGaussianModel σ)

theorem fix_copy_of_steps (τ : Symmetry) (φ : X.M.Hom X.M)
    (fix : ∀ (u : PartitionProfile) (c : ℝ),
      φ.app (action(τ).app ((X.filtration u).step c)) = action(τ).app ((X.filtration u).step c))
    {ι : Type} [Fintype ι] (S : X.M.Sub ι) :
    φ.app (action(τ).app S) = action(τ).app S := by
  have closed : IsClosed {T : X.M.Sub ι | φ.app (action(τ).app T) = action(τ).app T} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine (X.dense ι).induction (fun T mem => ?_) closed S
  change IsDefinableFrom X.steps T at mem
  clear S closed
  induction mem with
  | of_mem mem =>
    obtain ⟨⟨u,c⟩,rfl⟩ := mem
    exact fix u c
  | top => simp
  | bot => simp
  | mapSup _ _ _ l r => rw [Hom.app_mapSup,Hom.app_mapSup,l,r]
  | infComap _ _ _ l r => rw [Hom.app_infComap,Hom.app_infComap,l,r]

theorem copied_complement (σ : Symmetry) {A C : X.M.Sub Unit} (g : IsCompl A C) :
    IsCompl (action(σ).app A) (action(σ).app C) := by
  constructor
  · rw [disjoint_iff,← Hom.app_inf,g.inf_eq_bot,Reduction.app_bot]
  rw [codisjoint_iff,← Hom.app_sup,g.sup_eq_top,Reduction.app_top]

theorem fixed_opposite (σ τ : Symmetry)
    (orth : ∀ u w : PartitionProfile, ⟪σ • X.filtration u,τ • X.filtration w⟫ = 0)
    {a : ℝ} (ha : a ≠ 0) {b v : PartitionProfile}
    (opp : IsOpposite (X.filtration b) (X.filtration v))
    (h : IsCompl ((X.filtration b).step (-a)) ((X.filtration v).step a))
    (t : F) (ht : t ≠ 0) (S : X.M.Sub Unit) :
    (splitScale (copied_complement X σ h) t ht).app (action(τ).app S) = action(τ).app S := by
  let D := (X.filtration v).step a
  refine fix_copy_of_steps X τ _ ?_ S
  intro w c
  let p : Splitting (X.M.Sub Unit) :=
    ⟨σ • X.filtration b,σ • X.filtration v,by
      rw [IsOpposite,← group_smul_coneAdd,show X.filtration b ∔ X.filtration v = 0 from opp,
        group_smul_zero]⟩
  have below : p.below (-a) = action(σ).app D := by
    change (⨆ r ∈ Set.Ioi (- -a), (σ • X.filtration v).step r) =
      (σ • X.filtration v).step a
    rw [neg_neg,X.symmetry_smul_filtration]
    rcases lt_or_gt_of_ne ha with f | f
    · exact negative_step_right X.toGaussianModel _ f
    exact positive_step_right X.toGaussianModel _ f
  have splits : p.Splits (τ • X.filtration w) := by
    rw [Splitting.Splits,CatZeroCone.Splits,show p.up ∔ p.down = 0 from p.isOpposite,
      CatZeroCone.inner_comm _ p.up,CatZeroCone.inner_comm _ p.down]
    simp [p,orth]
  have le := splits.step_le_inf_sup_inf c (-a)
  rw [below] at le
  exact splitScale_graded _ ht le

theorem independent_split :
    ∃ A C D : X.M.Sub Unit, IsDefinableFrom X.steps A ∧ IsDefinableFrom X.steps C ∧
      IsDefinableFrom X.steps D ∧ ∃ g : IsCompl A C, C ≠ D ∧ ∃ h : IsCompl A D,
        (∀ (t : F) (ht : t ≠ 0) (S : X.M.Sub Unit),
          (splitScale h t ht).app ((R).app S) = (R).app S) ∧
        (∀ (t : F) (ht : t ≠ 0) (S : X.M.Sub Unit),
          (splitScale g t ht).app ((R).app S) = (R).app S) := by
  obtain ⟨a,u,v,ha,oppU,oppV,g,h,ne⟩ := binary_complements X
  let b := PartitionProfile.block 1 {(2,0)}
  let A := (X.filtration b).step (-a)
  let C := (X.filtration u).step a
  let D := (X.filtration v).step a
  have mem (w : PartitionProfile) (c : ℝ) :
      IsDefinableFrom X.steps ((L).app ((X.filtration w).step c)) :=
    .of_mem (X.smul_mem_steps _ _ ⟨(w,c),rfl⟩)
  refine ⟨(L).app A,(L).app C,(L).app D,mem _ _,mem _ _,mem _ _,copied_complement X (Symmetry.copy 0) g,
    ?_,copied_complement X (Symmetry.copy 0) h,?_,?_⟩
  · intro eq
    have width := interval_width h g ne
    have dimEq : dim (C ⊓ D) = dim C := by
      rw [← (L).dim_app (C ⊓ D),(L).app_inf,← eq,inf_idem,Reduction.dim_app]
    exact width.ne (sub_eq_zero.mpr dimEq.symm).symm
  · exact fixed_opposite X (Symmetry.copy 0) (Symmetry.copy 1) X.inner_copy_filtration ha oppV h
  exact fixed_opposite X (Symmetry.copy 0) (Symmetry.copy 1) X.inner_copy_filtration ha oppU g

end JetGeometry
