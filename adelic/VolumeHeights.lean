import DegreeTables
import EnergyCongruence

/-!
# Height relations from log volumes

The input is a family of global and local log volumes on
labelled matrices. The test uses finite consistency and rank
values. The equivalence concerns entire height relations,
including points that have no finite upper bound.
-/

noncomputable section
open NumberField Discrete ValuedModule GaussianModel GaussianModel.Definable
  FreeAbelianGroup AdelicModel RankModule Finset IsDedekindDomain Filter Topology
open scoped NNReal

namespace HeightGeometry.Prices

variable {K : Type} [Field K] [NumberField K] (J : Gaussian.LocalLogVolumeFamily K)

local notation "L₀" => (J.localLattices : GlobalLattices J.model)
local notation "D₀" => J.model.Definable
local notation "V" => FreeAbelianGroup J.model.Definable
local notation "sub" => J.model.M.Sub Unit
local notation "isIn(" A ")" => IsDefinableFrom J.model.steps A
open CatZeroCone CatZeroCone.Ultralimit RealFiltration FiltrationCone
open scoped RealInnerProductSpace
local notation "points" => Ultrapower J.model.M.Filtration
local notation "domain" => Set.ofPred (fun A : sub => IsDefinableFrom J.model.steps A)

/-- Compute a rank value with the specified numerical table. -/
def volumeEnergy (b : sub → ℝ) (x : points) (t : ℝ) : ℝ :=
  rankValue domain (Degree.tilt (fun k A => b A / (k.factorial:ℝ)) x t)

/-- A relation on weights and real bounds. -/
def cost (b : sub → ℝ) (x : points) (c : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ‖x‖^2 - volumeEnergy J b x t ≤ 2*t*c

variable {η : J.model.Definable → ℝ} (h : Allowed J.localLattices η)

local notation "model" => (FiltrationCone.mk (realize J h))

theorem energy_eq {b : sub → ℝ} (eq : ∀ S, isIn(S) → (realize J h).boxDeg 0 S = b S)
    (x : points) (t : ℝ) :
    arithmeticEnergy (X := model) x t = volumeEnergy J b x t := by
  unfold arithmeticEnergy volumeEnergy
  apply rank_congr (D := domain) IsDefinableFrom.top
  intro k S hS
  simp only [Degree.tilt,arithmeticTable,eq S hS]
  rfl

theorem relation_eq {b : sub → ℝ}
    (eq : ∀ S, isIn(S) → (realize J h).boxDeg 0 S = b S) :
    (HeightLE (X := model)) = cost J b := by
  funext x c
  apply propext
  rw [height_by_energy]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  exact iff_of_eq (congrArg (fun r : ℝ => ‖x‖^2 - r ≤ 2*t*c) (energy_eq J h eq x t))

theorem possible_heights (H : points → ℝ → Prop) :
    (∃ η, ∃ h : Allowed L₀ η, HeightLE (X := FiltrationCone.mk (realize J h)) = H) ↔
      ∃ b, Admissible J b ∧ cost J b = H := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(realize J hv).boxDeg 0,(table_iff J _).mpr ⟨v,hv,fun _ _ => rfl⟩,
      (relation_eq J hv (b := (realize J hv).boxDeg 0) (fun _ _ => rfl)).symm⟩
  rintro ⟨b,hb,rfl⟩
  obtain ⟨v,hv,eq⟩ := (table_iff J b).mp hb
  exact ⟨v,hv,relation_eq J hv eq⟩

theorem all_number_fields (K : Type) [Field K] [NumberField K] :
    ∃ J : Gaussian.LocalLogVolumeFamily K, ∃ b, Admissible J b ∧
      ∃ η, ∃ h : Allowed J.localLattices η,
        HeightLE (X := FiltrationCone.mk (realize J h)) = cost J b := by
  obtain ⟨V₀⟩ := Gaussian.LocalLogVolumeFamily.nonempty K
  obtain ⟨b,hb⟩ := table_exists V₀
  exact ⟨V₀,b,hb,(possible_heights V₀ _).mpr ⟨b,hb,rfl⟩⟩

end HeightGeometry.Prices
