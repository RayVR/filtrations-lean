import FiniteCalibration
import FreeDirections

/-!
# No finite calibration of absolute degrees

For one fixed family over any number field, prescribe finitely
many subspaces. Two heights allowed by the construction give the
same degrees on these subspaces for every radius. They agree on
all arithmetic sweeps and on the entire limit height relation.
Some threshold at one fixed binary site distinguishes the degrees.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix Discrete Gaussian
open GaussianModel.Definable GlobalLattices
open scoped NNReal
namespace HeightGeometry.Prices
variable (K : Type) [Field K] [NumberField K]
local notation "room₀" => (Real.log 2 / 2)

open Tower FiltrationCone
local notation "choices(" F ")" => ({φ // Allowed (LocalLogVolumeFamily.localLattices F) φ})
local notation "mdl(" F "," f ")" => (realize F (Subtype.property f))
local notation "cone(" F "," f ")" => (FiltrationCone.mk mdl(F,f))
local notation "degree(" F "," f "," l "," U ")" => (AdelicModel.boxDeg mdl(F,f) l U)

local notation "std" => (Finsupp.single ((2,0) : Site) (Real.sqrt (Real.log 2))⁻¹)
local notation "probe(" F "," a ")" => (RealFiltration.step
  (GaussianModel.filtration (GaussianLogVolume.model (LocalLogVolumeFamily.toGaussianLogVolume F)) (PartitionProfile.ofCoeffs std)) a)

theorem no_finite_price :
    ∃ F : LocalLogVolumeFamily K, ∀ {J : Type} [Fintype J] (D : J → F.model.Definable),
      ∃ f g : choices(F),
        (∀ j, ∀ l : (D j).ι → ℝ,
          degree(F,f,l,((D j).sub)) = degree(F,g,l,((D j).sub))) ∧
        SameSweeps mdl(F,f) mdl(F,g) ∧
        (∀ x : cone(F,f), ∀ Λ : ℝ≥0,
          lipschitzHeight (A := cone(F,f)) Λ x = lipschitzHeight (A := cone(F,g)) Λ x) ∧
        (∀ x : cone(F,f), ∀ a, HeightLE (X := cone(F,f)) x a ↔ HeightLE (X := cone(F,g)) x a) ∧
        ∃ a : ℝ, ∀ l : Unit → ℝ,
          degree(F,f,l,probe(F,a)) ≠ degree(F,g,l,probe(F,a)) := by
  obtain ⟨F,η,ok,room,X,Y,dis,parts,fixed,sep,m,vis⟩ := free_directions K
  refine ⟨F,?_⟩
  intro J _ D
  let T := Fin (Fintype.card J + 1)
  have more : Fintype.card J < Fintype.card T := by simp [T]
  exact finite_calibration F (X := fun i : T => X i.val) (Y := fun i : T => Y i.val)
    (fun i => dis i.val) (fun i _ _ => parts i.val) (fun i => fixed i.val) ok room
    (fun i j d => sep i.val j.val (fun e => d (Fin.ext e))) (fun i => m i.val) (fun i => vis i.val)
    (half_pos (Real.log_pos (by norm_num))) more D

end HeightGeometry.Prices
