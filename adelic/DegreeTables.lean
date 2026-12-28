import PriceConstraints
import New.Model.Adelic.LocalPairing

/-!
# Which degree tables are realizable?

The upper requests include every matrix. For a lower request,
choose a matrix and a finite set of places at finite depth.
Combine the choices for the entire table with all the upper
requests. Finite consistency of these inequalities suffices.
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

/-- A condition on the log volumes and a table of numbers.
The same set of lower requests works for every entry. -/
def Admissible (b : sub → ℝ) : Prop :=
  ∃ E : Set (V × ℝ), Compatible J (caps J b ∪ E) ∧
    ∀ S, isIn(S) → ∀ c : ℝ, c < b S →
      ∃ w, Term J S w ∧ (-w.1,w.2-c) ∈ E

theorem table_iff (b : sub → ℝ) :
    Admissible J b ↔
    ∃ η, ∃ h : Allowed L₀ η, ∀ S, isIn(S) → (realize J h).boxDeg 0 S = b S := by
  constructor
  · rintro ⟨E,ok,low⟩
    obtain ⟨η,h,all⟩ := (compatible_iff J _).mp ok
    have upper := (caps_iff J b h).mp fun z hz => all z (.inl hz)
    refine ⟨η,h,fun S inside => le_antisymm (upper S inside) ?_⟩
    apply le_of_forall_lt_imp_le_of_dense
    intro c lt
    obtain ⟨w,hw,request⟩ := low S inside c lt
    have le := all _ (.inr request)
    change lift η (-w.1) ≤ w.2-c at le
    rw [map_neg] at le
    linarith only [le,term_high J h hw]
  rintro ⟨η,h,hits⟩
  let E : Set (V × ℝ) := {p | ∃ S, isIn(S) ∧ ∃ w, Term J S w ∧
    ∃ c < lift η w.1 + w.2, p = (-w.1,w.2-c)}
  refine ⟨E,(compatible_iff J _).mpr ⟨η,h,?_⟩,?_⟩
  · rintro z (hz|⟨S,_,w,_,c,lt,rfl⟩)
    · exact (caps_iff J b h).mpr (fun S inside => (hits S inside).le) z hz
    change lift η (-w.1) ≤ w.2-c
    rw [map_neg]
    linarith only [lt]
  intro S inside c lt
  rw [← hits S inside] at lt
  obtain ⟨w,hw,hi⟩ := term_near J h inside lt
  exact ⟨w,hw,S,inside,w,hw,c,hi,rfl⟩

theorem table_exists : ∃ b, Admissible J b := by
  obtain ⟨η,h,_⟩ := realize_extreme J 0
  exact ⟨(realize J h).boxDeg 0,(table_iff J _).mpr ⟨η,h,fun _ _ => rfl⟩⟩

private theorem exchange_box (A : AdelicModel K) {S T : A.M.Sub Unit}
    (hS : IsDefinableFrom A.steps S) (hT : IsDefinableFrom A.steps T) :
    A.boxDeg 0 S + A.boxDeg 0 T ≤ A.boxDeg 0 (S ⊓ T) + A.boxDeg 0 (S ⊔ T) + 1 := by
  simpa [AdelicModel.adelicDeg,GlobalLattices.pair] using! A.slope_inequality_row hS hT
    (l := 0) (r := 1) (b := 0) (x := 0) (z := 0) (s := ∅)
    (by simp [NumberField.house]) (by simp)

theorem table_lattice {b : sub → ℝ} (ok : Admissible J b) :
    b ⊥ = 0 ∧ ∀ S T, isIn(S) → isIn(T) →
      b S + b T ≤ b (S ⊓ T) + b (S ⊔ T) + 1 := by
  obtain ⟨η,h,eq⟩ := (table_iff J b).mp ok
  let A := realize J h
  refine ⟨(eq _ .bot).symm.trans (A.boxDeg_bot (l := 0)),fun S T hS hT => ?_⟩
  rw [← eq S hS,← eq T hT,← eq _ (.inf hS hT),← eq _ (.sup hS hT)]
  exact exchange_box A hS hT

end HeightGeometry.Prices
