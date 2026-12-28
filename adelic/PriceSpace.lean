import AllowedTransport
import PresentedDegrees

/-!
# Either disjoint or identical sets of degree tables

A single common table of unit box degrees suffices.
Every auxiliary height can then be transported, and
a single correspondence works for every power and radius.
-/

noncomputable section
open NumberField ValuedModule RankModule Gaussian
namespace HeightGeometry.Tower

variable {F : Type} [Field F] [NumberField F]
  {U V : LocalLogVolumeFamily F}
local notation "H(" J ")" => ({a // Prices.Allowed (LocalLogVolumeFamily.localLattices J) a})
local notation "M(" J "," a ")" => (Prices.realize J (Subtype.property a))
variable (α : {a // Prices.Allowed U.localLattices a})
  (β : {b // Prices.Allowed V.localLattices b})

theorem matching_prices (h : SameGains M(U,α) M(V,β)) :
    ∃ (f : U.model.M.Hom V.model.M) (e : H(U) ≃ H(V)),
      PreservesMarks M(U,α) M(V,β) f ∧ SamePairings M(U,α) M(V,β) f ∧
      ∀ a : H(U), PreservesDegrees M(U,a) M(V,e a) f := by
  obtain ⟨f,g,⟨hf,hp⟩,⟨hg,hq⟩,_⟩ :=
    EqualCosts.isomorphism (costs_iff_geometry.mpr (gains_iff_geometry.mp h))
  obtain ⟨e,prices⟩ := price_correspondence hf hp hg hq
  refine ⟨f,e,hf,hp,fun a => ?_⟩
  exact price_degrees (A := M(U,a)) (B := M(V,e a)) (f := f) (g := g)
    hf hp hg hq (prices a)

theorem tables_iff_gains :
    (∃ (a : H(U)) (b : H(V)), SameUnitValues M(U,a) M(V,b)) ↔ SameGains M(U,α) M(V,β) := by
  constructor
  · rintro ⟨a,b,h⟩
    have k : SameGraphDrops M(U,a) M(V,b) := SameUnitValues.graphs h
    have e : SameGains M(U,a) M(V,b) := gains_iff_geometry.mpr (graphs_iff_geometry.mp k)
    exact @e
  intro h
  obtain ⟨f,e,hf,_,r⟩ := matching_prices α β h
  exact ⟨α,e α,PreservesDegrees.values (r α) hf⟩

theorem all_tables_iff_gains :
    (∃ e : H(U) ≃ H(V), ∀ a, SameUnitValues M(U,a) M(V,e a)) ↔ SameGains M(U,α) M(V,β) := by
  constructor
  · rintro ⟨e,h⟩
    exact (tables_iff_gains α β).mp ⟨α,e α,h α⟩
  intro h
  obtain ⟨f,e,hf,_,r⟩ := matching_prices α β h
  exact ⟨e,fun a => PreservesDegrees.values (r a) hf⟩

end HeightGeometry.Tower
