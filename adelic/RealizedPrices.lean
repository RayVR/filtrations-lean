import AdelicPrices
import New.Model.Adelic.Degree.SlopeInequality

/-!
# Realization of the extremal prices

Fix the global and local log volumes. Every additive valuation
of the equations gives an adelic model with the same lattices.
A chosen signed sum of heights attains its sharp bound in
one of these models.
-/

noncomputable section
open NumberField Discrete ValuedModule GaussianModel GaussianModel.Definable
  FreeAbelianGroup AdelicModel RankModule Finset IsDedekindDomain Filter Topology
open scoped NNReal

namespace HeightGeometry.Prices

variable {K : Type} [Field K] [NumberField K] (J : Gaussian.LocalLogVolumeFamily K)

local notation "L₀" => (J.localLattices : GlobalLattices J.model)
local notation "D₀" => J.model.Definable

variable {η : J.model.Definable → ℝ}

/-- Leave the choice of the invariant height open. -/
def realize (h : Allowed L₀ η) : AdelicModel K where
  toGaussianModel := J.model
  dense := J.dense_isDefinableFrom
  dist_truncate_sq_le x := J.dist_truncate_sq_le (J.normalizingFactor • x)
  lattices := J.localLattices
  lattice_step_mem_uIcc := by
    intro v ξ ζ a b
    let c := J.normalizingFactor
    have same (u t) : (L₀ v).lattice ((J.model.filtration (.ofCoeffs u)).step t) =
        (J.Δ v).stepLattice (Gaussian.frame 1 (c • u, -t)) := by
      simpa [Gaussian.frame,PartitionProfile.ofCoeffs_smul] using!
        congrArg (·.1) (J.localLattices_step v (c • .ofCoeffs u,-t))
    simp only [same,smul_add,neg_add]
    exact (J.Δ v).stepLattice_add_mem_uIcc 1 (c • ξ,-a) (c • ζ,-b) 1
  η := η
  η_add := h.2.1
  η_infKer_add_le A _ _ p s n := by linarith only [h.1 _ _ _ (.infKer p s n)]
  η_smul := h.2.2

theorem realize_extreme (x : FreeAbelianGroup D₀) :
    ∃ η, ∃ h : Allowed L₀ η, lift (realize J h).η x = supportValue (equations L₀) x :=
  by
    obtain ⟨v,hv,eq⟩ := sharp_height J.hadamardBound x
    exact ⟨v,hv,eq⟩

theorem supports_bound (h : Allowed L₀ η) (x : FreeAbelianGroup D₀) :
    lift (realize J h).η x ≤ supportValue (equations L₀) x :=
  (allowed_iff.mp h).le (equations_total _) x

theorem possible (K : Type) [Field K] [NumberField K] :
    ∃ J : Gaussian.LocalLogVolumeFamily K, ∀ x : FreeAbelianGroup J.model.Definable,
      ∃ η, ∃ h : Allowed J.localLattices η,
        lift (realize J h).η x = supportValue (equations J.localLattices) x := by
  obtain ⟨V⟩ := Gaussian.LocalLogVolumeFamily.nonempty K
  exact ⟨V,realize_extreme V⟩

end HeightGeometry.Prices
