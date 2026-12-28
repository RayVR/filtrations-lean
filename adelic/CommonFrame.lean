import AdditiveFrame

/-!
# The same finite diagrams for all fields of one degree

Fix the reference, axes and diagonal. Even the points of
the entire diagram at every level can coincide. To read
an arithmetic height one still needs the graphs.
-/

noncomputable section
open Filter Topology Module NumberField Function Set
namespace HeightGeometry.Coordinates
variable {L : Type} [Field L] [NumberField L]
local notation "Sub" R:max => AddSubgroup (R × R × R)
variable {U V : Type*} [Dist U] [Dist V]
variable {M : Type} [Field M] [NumberField M]

theorem Measures.index {C : ∀ n, Level L n → U} (h : Measures C) (n : ℕ) (H : Level L n) :
    3 * Marks.reading (C n ⊤) (C n H) = Real.log H.index / (finrank ℚ L : ℝ) := by
  rw [h.2,AddSubgroup.index_comap_of_surjective _
    (three_onto _ (reduce_surjective _))]

theorem Measures.transport {C : ∀ n, Level L n → U} (h : Measures C)
    (eq : finrank ℚ L = finrank ℚ M) (e : 𝓞 M ≃+ 𝓞 L) :
    Measures (L := M) (fun n H => C n (Coordinates.transport (additive e n) H)) := by
  constructor
  · intro n H J
    dsimp only
    rw [OrderIso.map_top,h.1,OrderIso.le_iff_le]
  intro n H
  dsimp only
  rw [OrderIso.map_top,h.index,transport_index,eq,
    AddSubgroup.index_comap_of_surjective _ (three_onto _ (reduce_surjective _))]

open Discrete RankModule
variable {K : Type} [Field K]
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)

theorem common (L M : Type) [Field L] [Field M] [NumberField L] [NumberField M]
    (eq : finrank ℚ L = finrank ℚ M) :
    ∃ (C : ∀ n, Level L n → (W).M.Sub Unit) (B : ∀ n, Level M n → (W).M.Sub Unit),
      Measures C ∧ Measures B ∧
      (∀ n H, dim (C n H) = 1/2) ∧ (∀ n H, dim (B n H) = 1/2) ∧
      ∀ n, ∃ f : Level M n ≃o Level L n, Framed f ∧ ∀ H, B n H = C n (f H) := by
  obtain ⟨C,hc,half⟩ := levels lim sym L
  let e := integers eq.symm
  exact ⟨C,_,hc,hc.transport eq e,half,fun _ _ => half _ _,
    fun n => ⟨transport (additive e n),transport_frame _,fun H => rfl⟩⟩

end HeightGeometry.Coordinates
