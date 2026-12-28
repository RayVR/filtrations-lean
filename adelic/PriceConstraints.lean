import DegreeTerms

/-!
# Simultaneous constraints on a model

All extra inequalities must hold in a single model. They can
form an infinite set. Failure has a certificate from finite
addition, with zero left side and negative right side.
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

/-- Test additional requests against the original equations. -/
def Compatible (E : Set (V × ℝ)) : Prop :=
  Consistent (AddSubmonoid.closure ((equations L₀ : Set (V × ℝ)) ∪ E))

theorem compatible_iff (E : Set (V × ℝ)) :
    Compatible J E ↔
      ∃ η, Allowed L₀ η ∧ ∀ z ∈ E, lift η z.1 ≤ z.2 := by
  have t : Total (AddSubmonoid.closure ((equations L₀ : Set (V × ℝ)) ∪ E)) := by
    intro x
    obtain ⟨c,hc⟩ := equations_total L₀ x
    exact ⟨c,AddSubmonoid.subset_closure (.inl hc)⟩
  rw [Compatible,← supports_iff t]
  constructor
  · rintro ⟨φ,hφ⟩
    let η := lift.symm φ
    have eq : lift η = φ := lift.apply_symm_apply _
    rw [supports_closure] at hφ
    refine ⟨η,allowed_iff.mpr ?_,fun z hz => ?_⟩
    · rw [eq]
      exact fun x c h => hφ x c (.inl h)
    rw [eq]
    exact hφ _ _ (.inr hz)
  rintro ⟨η,hη,extra⟩
  refine ⟨lift η,(supports_closure _ _).mpr ?_⟩
  rintro x c (h|h)
  · exact allowed_iff.mp hη _ _ h
  exact extra (x,c) h

theorem inconsistent_iff (E : Set (V × ℝ)) :
    (¬∃ η, Allowed L₀ η ∧ ∀ z ∈ E, lift η z.1 ≤ z.2) ↔
    ∃ c : ℝ, (0,c) ∈ AddSubmonoid.closure ((equations L₀ : Set (V × ℝ)) ∪ E) ∧ c < 0 := by
  rw [← compatible_iff]
  simp only [Compatible,Consistent,not_forall,not_le,exists_prop]

/-- The upper comparisons for every unit box at once. -/
def caps (b : sub → ℝ) : Set (V × ℝ) :=
  {z | ∃ S, isIn(S) ∧ ∃ w, Term J S w ∧ z = (w.1,b S - w.2)}

theorem caps_iff (b : sub → ℝ) {η : J.model.Definable → ℝ} (h : Allowed L₀ η) :
    (∀ z ∈ caps J b, lift η z.1 ≤ z.2) ↔
      ∀ S, isIn(S) → (realize J h).boxDeg 0 S ≤ b S := by
  constructor
  · intro all S inside
    refine (terms_bound J h inside _).mpr fun w hw => ?_
    exact le_sub_iff_add_le.mp (all _ ⟨S,inside,w,hw,rfl⟩)
  rintro all z ⟨S,inside,w,hw,rfl⟩
  exact le_sub_iff_add_le.mpr ((term_high J h hw).trans (all S inside))

theorem upper_table (b : sub → ℝ) :
    Compatible J (caps J b) ↔
      ∃ η, ∃ h : Allowed L₀ η, ∀ S, isIn(S) → (realize J h).boxDeg 0 S ≤ b S := by
  rw [compatible_iff]
  exact ⟨fun ⟨η,h,hb⟩ => ⟨η,h,(caps_iff J b h).mp hb⟩,
    fun ⟨η,h,hb⟩ => ⟨η,h,(caps_iff J b h).mpr hb⟩⟩

end HeightGeometry.Prices
