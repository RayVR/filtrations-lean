import AngleRecovery
import FlagEmbedding

/-!
# The sphere of all apartments in the rank lattice

For any two weighted flags with nonzero images, the
distance of the steps at zero is the normalized angle.
Length and a subspace of rank one half recover the
metric on the whole union of apartments.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Module RankModule MetricLattice
  RealFiltration CatZeroCone MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Flags

variable {k V K I : Type} [Field k] [AddCommGroup V] [Module k V] [Field K]
  [Fintype k] [Fintype I]
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)

theorem angular_flags (b₀ : Basis I k V) :
    ∃ p : Flag I k V → (W).M.Filtration, Function.Injective p ∧
      (∀ (b : Basis I k V) x, ‖p (flag b x)‖ ^ 2 =
        (∑ i, x i ^ 2) * Real.log (Fintype.card k)) ∧
      (∀ (b : Basis I k V) x y, p (flag b (x+y)) = p (flag b x) ∔ p (flag b y)) ∧
      (∀ A, 0 < ‖p A‖ → dim ((p A).step 0) = 1/2) ∧
      (∀ A B, 0 < ‖p A‖ → 0 < ‖p B‖ →
        dist ((p A).step 0) ((p B).step 0) =
          Real.arccos (⟪p A,p B⟫ / (‖p A‖ * ‖p B‖)) / Real.pi) ∧
      (∀ A B, 0 < ‖p A‖ → 0 < ‖p B‖ →
        ⟪p A,p B⟫ = ‖p A‖ * ‖p B‖ * Real.cos (Real.pi * dist ((p A).step 0) ((p B).step 0))) := by
  obtain ⟨p,inj,all⟩ := contains_flags lim sym b₀
  let F (b : Basis I k V) (x : I → ℝ) := p (flag b x)
  have one := Frame.one (W)
  have norm (b : Basis I k V) (x : I → ℝ) : ‖F b x‖^2 = (square x k : ℝ) :=
    FlatLaw.normal_norm one (q := square x k) (x := F b x) ((all b).2.2.1 x)
  have law (b : Basis I k V) (x : I → ℝ) (t : ℝ) :
      val ((F b x).step t) =
        (gaussianReal 0 ⟨‖F b x‖^2,sq_nonneg _⟩).real (Set.Ici t) := by
    have eq : (⟨‖F b x‖^2,sq_nonneg _⟩ : ℝ≥0) = square x k :=
      NNReal.eq (norm b x)
    rw [eq]
    exact (all b).2.2.1 x t
  refine ⟨p,inj,norm,fun b => (all b).1,?_,?_,?_⟩
  · rintro ⟨_,b,x,rfl⟩ hx
    exact Angles.half_step (F b) (law b) (x := x) hx
  · intro A B
    obtain ⟨b,x,y,rfl,rfl⟩ := common A B
    exact Angles.angular_distance (F b) (all b).1 (all b).2.1 one (law b) (x := x) (y := y)
  intro A B
  obtain ⟨b,x,y,rfl,rfl⟩ := common A B
  exact Angles.pairing (F b) (all b).1 (all b).2.1 one (law b) (x := x) (y := y)

end HeightGeometry.Flags
