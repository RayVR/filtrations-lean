import DegreeSupport
import ParabolicStage
import CenteredHeight

/-!
# The marked filtration as a point of a support set

Use the parabolic degrees of single subbundles at the original
stages. The point of least norm is the regular part of the
marked filtration. This is the full filtration for centered marks,
including the digit points.
-/

noncomputable section
open ParabolicBundle RankModule WeightCone BundleFiltration LimitBundleFiltration
  CatZeroCone CatZeroCone.Ultralimit Filter Topology Finset RealFiltration MetricLattice
  JetGeometry
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Layers

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

local notation "W" => Ultrapower M.Filtration
local notation "B" => LimitBundleFiltration W
local notation "U" => (hyperfilter ℕ)
local notation "allB" => (ofConst U (indicator (⊤ : Subbundle M)) : B)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : B)
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) : B)

variable {I : Type} [Fintype I] (ν : I ↪ OnePoint K) (z : I → Ultrapower M.Filtration)

local notation "gain(" p ")" => (∑ i, localParabolicDegree (ν i) (z i) (p))
local notation "markAt(" k ")" =>
  (fun i => scale (Ultrapower M.Filtration) k • Ultralimit.out (z i) k)
local notation "Γ" => (fun (k : ℕ) (A : Subbundle M) =>
  BundleFiltration.parabolicDegree ν markAt(k) (indicator A) / (scale (Ultrapower M.Filtration) k : ℝ))
local notation "P" => degreeSupport (Subbundle.finiteDegree M) Γ

theorem parabolic_mass :
    Tendsto (fun k => Γ k ⊤) U (𝓝 (∑ i, (z i).mean)) := by
  have level (i : I) :
      Tendsto (fun k => BundleFiltration.localDegree (ν i) (markAt(k) i)
        (indicator (⊤ : Subbundle M)) / scale W k) U (𝓝 (z i).mean) := by
    rw [← local_top (ν i) (z i)]
    apply tendsto_localDegree_div_scale (ν i) _ (Represents.const _)
    have nz (k : ℕ) := (scale_pos W k).ne'
    simpa only [inv_smul_smul₀ (nz _)] using! (z i).represents_out
  simpa only [parabolicDegree_indicator,Subbundle.quotientDegree_top,sub_zero,sum_div] using!
    tendsto_finsetSum Finset.univ (fun i _ => level i)

theorem marked_minimum :
    let h := boundedPart (hnFiltration ν z)
    h ∈ P ∧ ∀ p ∈ P, ‖h‖^2 + dist h p ^ 2 ≤ ‖p‖^2 := by
  obtain ⟨me,ok⟩ := subbundle_feasible ν z
  refine ⟨⟨me.symm ▸ parabolic_mass ν z,(uniform_parabolic ν z _).mp ok⟩,fun p hp => ?_⟩
  exact subbundle_minimum ν z (tendsto_nhds_unique hp.1 (parabolic_mass ν z))
    ((uniform_parabolic ν z p).mpr hp.2)

theorem marked_recovery (y : B) :
    y = boundedPart (hnFiltration ν z) ↔ y ∈ P ∧ ∀ p ∈ P, ‖y‖^2 ≤ ‖p‖^2 :=
  unique_minimum (marked_minimum ν z).1 (marked_minimum ν z).2 _

end HeightGeometry.Layers

open NumberField FiltrationCone Discrete ModP

namespace HeightGeometry

theorem centered_recovery {F I : Type} [Field F] [NumberField F] [Fintype I]
    {X : FiltrationCone F} (ν : I ↪ OnePoint F) (z : I → X) [∀ i, IsCentered (z i)]
    (y : LimitBundleFiltration X) :
    let g := fun (k : ℕ) (A : Subbundle X.M) =>
      BundleFiltration.parabolicDegree ν (fun i => (k.factorial:ℝ≥0) • (z i).out k)
        (indicator A) / (k.factorial:ℝ)
    let C := degreeSupport (Subbundle.finiteDegree X.M) g
    y = hnFiltration ν z ↔ y ∈ C ∧ ∀ p ∈ C, ‖y‖^2 ≤ ‖p‖^2 := by
  have eq := Layers.marked_recovery ν z y
  rw [fixed_hn ν (fun i => centered_fixed (z i))] at eq
  exact eq

end HeightGeometry
