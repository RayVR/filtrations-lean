import PriceSpace
import LimitGeometry

/-!
# One isometry for all admissible height relations

The map on the underlying cone is independent of
the choice of auxiliary height. The corresponding
choices preserve each Lipschitz height and the
full height relation, including infinite values.
-/

noncomputable section
open NumberField ValuedModule RankModule Gaussian FiltrationCone
namespace HeightGeometry.Tower

variable {F : Type} [Field F] [NumberField F]
  {U V : LocalLogVolumeFamily F}
local notation "H(" J ")" => ({a // Prices.Allowed (LocalLogVolumeFamily.localLattices J) a})
local notation "M(" J "," a ")" => (Prices.realize J (Subtype.property a))
variable (α : {a // Prices.Allowed U.localLattices a})
  (β : {b // Prices.Allowed V.localLattices b})
open CatZeroCone.Ultralimit
open scoped NNReal
local notation "C(" J "," a ")" => (FiltrationCone.mk M(J,a))

theorem simultaneous_heights (h : SameGains M(U,α) M(V,β)) :
    ∃ (f : U.model.M.Hom V.model.M) (e : H(U) ≃ H(V)),
      PreservesMarks M(U,α) M(V,β) f ∧ SamePairings M(U,α) M(V,β) f ∧
      ∀ a : H(U), PreservesDegrees M(U,a) M(V,e a) f ∧
      (∀ (Λ : ℝ≥0) (x : C(U,a)), lipschitzHeight (A := C(U,a)) Λ x =
        lipschitzHeight (A := C(V,e a)) Λ (f.subspaceHom.mapUltralimit x)) ∧
      ∀ (x : C(U,a)) b, HeightLE (X := C(U,a)) x b ↔
        HeightLE (X := C(V,e a)) (f.subspaceHom.mapUltralimit x) b := by
  obtain ⟨f,e,hf,hp,degrees⟩ := matching_prices α β h
  refine ⟨f,e,hf,hp,fun a => ⟨degrees a,?_⟩⟩
  have eq : SameUnitValues M(U,a) M(V,e a) := PreservesDegrees.values (degrees a) hf
  have rev : SameUnitValues M(V,e a) M(U,a) := fun s q p => (eq s q p).symm
  have u : UnitLower C(U,a) C(V,e a) 1 0 := SameUnitValues.bound eq
  have v : UnitLower C(V,e a) C(U,a) 1 0 := SameUnitValues.bound rev
  obtain ⟨g,⟨hg,_,_,l,b⟩,_⟩ := transport_limit (SameUnitValues.graphs eq) u.relative v.relative
  have z : g = f := marks_unique hg hf
  subst g
  exact ⟨l,b⟩

end HeightGeometry.Tower
