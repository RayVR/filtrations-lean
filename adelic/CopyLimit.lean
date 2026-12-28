import BinaryOpposites

/-!
# Local permutations converge to a given copy

A relabeling on a large finite set agrees with the copy
on every fixed definable subspace. Continuity gives the
limit first on all subspaces and then on all filtrations.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F) (j : Fin 2)

local notation "r" => (relabelOn (indexCopy j))
local notation "f" => (fun E => GaussianModel.action X.toGaussianModel
  (Symmetry.ofLocalPerm (r E)))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy j))

private theorem relabel_definable {ι : Type} [Fintype ι] {S : X.M.Sub ι}
    (mem : IsDefinableFrom X.steps S) :
    ∀ᶠ E in atTop, (f E).app S = (R).app S := by
  induction mem with
  | of_mem mem =>
    obtain ⟨⟨u,c⟩,rfl⟩ := mem
    filter_upwards [eventually_smul_eq_copy j u] with E eq
    change (r E • X.filtration u).step c = (Symmetry.copy j • X.filtration u).step c
    rw [X.smul_filtration,X.symmetry_smul_filtration,eq]
  | top => simp
  | bot => simp
  | mapSup _ _ _ l g =>
    filter_upwards [l,g] with E left right
    rw [Hom.app_mapSup,Hom.app_mapSup,left,right]
  | infComap _ _ _ l g =>
    filter_upwards [l,g] with E left right
    rw [Hom.app_infComap,Hom.app_infComap,left,right]

theorem relabel_subspace {ι : Type} [Fintype ι] (S : X.M.Sub ι) :
    Tendsto (fun E => (f E).app S) atTop (𝓝 ((R).app S)) := by
  let m (E : Finset Site) (T : X.M.Sub ι) := (f E).app T
  have lip (E) : LipschitzWith 1 (m E) := LipschitzWith.mk_one (f E).dist_app_le
  have closed : IsClosed {T | Tendsto (m · T) atTop (𝓝 ((R).app T))} :=
    (LipschitzWith.uniformEquicontinuous m 1 lip).equicontinuous.isClosed_setOfPred_tendsto
      (R).continuous_app
  exact (X.dense ι).induction (fun _ mem =>
    tendsto_const_nhds.congr' ((relabel_definable X j mem).mono fun _ e => e.symm)) closed S

private theorem relabel_finite {y : X.M.Filtration} (fin : y.IsFinite) :
    Tendsto (fun E => r E • y) atTop (𝓝 (Symmetry.copy j • y)) := by
  let z := Symmetry.copy j • y
  have innerlim : Tendsto (fun E => ⟪r E • y,z⟫) atTop (𝓝 ⟪z,z⟫) := by
    let g (U : X.M.Sub Unit) := ⟪indicator U,z⟫
    have cont : Continuous g := by unfold g; fun_prop
    have l : Tendsto (fun E => fun U => g ((f E).app U))
        atTop (𝓝 (fun U => g ((R).app U))) :=
      tendsto_pi_nhds.mpr fun U => cont.continuousAt.tendsto.comp (relabel_subspace X j U)
    have eq (φ : X.M.Hom X.M) :
        ⟪RealFiltration.map φ.subspaceHom y,z⟫ = lovasz (fun U => g (φ.app U)) y := by
      rw [inner_eq_lovasz,lovasz_map]
      rfl
    change Tendsto (fun E => ⟪RealFiltration.map (f E).subspaceHom y,z⟫) atTop
      (𝓝 ⟪RealFiltration.map (R).subspaceHom y,z⟫)
    have hc := fin.continuous_lovasz.continuousAt.tendsto.comp l
    change Tendsto (fun E => lovasz (fun U => g ((f E).app U)) y) _
      (𝓝 (lovasz (fun U => g ((R).app U)) y)) at hc
    simpa only [eq] using! hc
  have sqLim : Tendsto (fun E => dist (r E • y) z ^ 2) atTop (𝓝 (dist z z ^ 2)) := by
    simp only [CatZeroCone.dist_sq_eq,z,norm_group_smul]
    exact tendsto_const_nhds.sub (innerlim.const_mul 2)
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq dist_nonneg,dist_self,zero_pow (by decide : (2 : ℕ) ≠ 0),Real.sqrt_zero] using sqLim.sqrt

theorem relabel_limit (y : X.M.Filtration) :
    Tendsto (fun E => r E • y) atTop (𝓝 (Symmetry.copy j • y)) := by
  let m (E : Finset Site) (w : X.M.Filtration) := r E • w
  have lip (E) : LipschitzWith 1 (m E) := (isometry_smul _ _).lipschitzWith
  have closed : IsClosed {w | Tendsto (m · w) atTop (𝓝 (Symmetry.copy j • w))} :=
    (LipschitzWith.uniformEquicontinuous m 1 lip).equicontinuous.isClosed_setOfPred_tendsto
      (isometry_smul _ _).continuous
  exact dense_isFinite.induction (fun _ fin => relabel_finite X j fin) closed y

end JetGeometry
