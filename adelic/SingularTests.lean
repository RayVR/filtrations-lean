import SingularFamily
import HeightProjection

/-!
# Indistinguishable constants in every public filtration cone

The test weights may have finite height at any divergent scale.
All their local degrees vanish on a continuum of orthogonal
members of the closed cone. Each member has degree zero.
A weight with the same singular component separates it from zero.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}

local notation "J" => Set.Ioi (1 : ℝ≥0)

theorem invisible_constants (A : FiltrationCone F) :
    ∃ (r : ℝ) (z : J → A), 0 < r ∧
      (∀ t, const (z t) ∈ hnClosure A ∧ (const (z t)).DegreeLE 0 ∧
        boundedPart (z t) = 0 ∧ ‖const (z t)‖^2 = r ∧
        (∀ s, localParabolicDegree s (z t) (const (z t)) = r) ∧
        ∀ (s : OnePoint F) (w : A), (∃ q : ℕ → ℝ≥0, (∀ n, 0 < q n) ∧
          Tendsto q (hyperfilter ℕ) atTop ∧ ∃ c, HeightGeometry.Rate.At q w c) →
            localParabolicDegree s w (const (z t)) = 0) ∧
      ∀ t u, t ≠ u → dist (const (z t)) (const (z u)) ^ 2 = 2*r := by
  obtain ⟨r,z,pos,one,orth⟩ := singular_family A.toGaussianModel
  refine ⟨r,z,pos,fun t => ⟨constant_mem _,degreeLE_const _,(one t).1,
    by rw [norm_const,(one t).2],fun s => ?_,fun s w hw => ?_⟩,fun t u ne => ?_⟩
  · rw [localParabolicDegree_const,inner_self,(one t).2]
  · rw [localParabolicDegree_const,boundedPart_pairing _ _ ((height_scale_iff w).mp hw),
      (one t).1,CatZeroCone.inner_zero_right]
  rw [dist_sq_eq,norm_const,norm_const,inner_const_const,orth t u ne,(one t).2,(one u).2]
  ring

end JetGeometry
