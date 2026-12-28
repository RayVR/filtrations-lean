import RelabelHeight
import CopyLimit

/-!
# Relabeling a prescribed family of weights

A sequence of finite relabelings acts as a specified copy on
the entire original cone and on any countable family in its
ultrapower. The choice depends on the family.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)

local notation "act" => (fun f : ℕ → X.M.Hom X.M => Ultralimit.map
  (𝒰 := hyperfilter ℕ) (fun k => RealFiltration.map
    (ValuedModule.Reduction.subspaceHom (ι := Unit) (ValuedModule.Hom.toReduction (f k)))))
local notation "localAt" => (fun (g : ℕ → LocalPerm) (k : ℕ) =>
  GaussianModel.action X.toGaussianModel (Symmetry.ofLocalPerm (g k)))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "oddMap" => (act (fun _ => R))

theorem copy_weights (j : Fin 2) (P : ℕ → X) :
    ∃ g : ℕ → LocalPerm,
      (∀ y : X.M.Filtration, relabelEquiv X g (ofConst _ y) = act (fun _ => X.action (Symmetry.copy j)) (ofConst _ y)) ∧
      ∀ i, relabelEquiv X g (P i) = act (fun _ => X.action (Symmetry.copy j)) (P i) := by
  obtain ⟨D,seq⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset Site))
  let r := relabelOn (indexCopy j)
  have pick (k : ℕ) : ∃ E : Finset Site, D k ≤ E ∧ ∀ i ∈ Finset.range (k+1),
      dist (r E • (P i).out k) (Symmetry.copy j • (P i).out k) < 1 / (k.factorial : ℝ) := by
    apply Eventually.exists (f := atTop)
    refine (eventually_ge_atTop (D k)).and ((eventually_all_finset _).mpr ?_)
    intro i _
    exact Metric.tendsto_nhds.mp (relabel_limit X j ((P i).out k)) _ (by positivity)
  choose E larger close using pick
  have cofinal := tendsto_atTop_mono larger seq
  let g := r ∘ E
  refine ⟨g,fun y => ?_,fun i => ?_⟩
  · have l := (relabel_represents X g (Represents.const y)).tendsto_dist
      (actions_represent (fun _ => X.action (Symmetry.copy j)) (Represents.const y))
    have lim : Tendsto (fun k => dist (g k • y) (Symmetry.copy j • y))
        (hyperfilter ℕ) (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp ((relabel_limit X j y).comp cofinal)).mono_left
        Nat.hyperfilter_le_atTop
    exact dist_eq_zero.mp (tendsto_nhds_unique l lim)
  have l := (relabel_represents X g (P i).represents_out).tendsto_dist
    (actions_represent (fun _ => X.action (Symmetry.copy j)) (P i).represents_out)
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  refine le_of_tendsto_of_tendsto l (tendsto_factorial_hyperfilter.const_div_atTop 1) ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop i)] with k hk
  exact (close k i (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).le

variable {A D : X.M.Sub Unit} (h : IsCompl A D)

theorem split_fix_copy
    (fix : ∀ (t : F) (ht : t ≠ 0) (S : X.M.Sub Unit),
      (splitScale h t ht).app ((R).app S) = (R).app S)
    (t : ℕ → F) (ht : ∀ k, t k ≠ 0) (x : X) :
    splitEquiv h t ht (oddMap x) = oddMap x := by
  have rep := actions_represent (fun _ => R) x.represents_out
  refine (actions_represent (fun k => splitScale h (t k) (ht k)) rep).unique rep fun k => ?_
  exact RealFiltration.ext fun _ => fix (t k) (ht k) _

end JetGeometry
