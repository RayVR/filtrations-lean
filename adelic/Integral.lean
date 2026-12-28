import Division
import Denominators

/-!
# The integral cotangent module at a height scale

A low integer has height small compared with the scale. Each
nonzero low integer acts invertibly on the relative differentials.
The dual over the integer ring is therefore zero.
-/

noncomputable section

open Filter Hyperrat Set Module

namespace ArithmeticLine

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale}

/-- The integer germs of sublinear logarithmic height. -/
def lowIntegers (L : U.Scale) : Subring (integers L) :=
  (smallHeightField L).toSubfield.toSubring.comap (integers L).subtype

local notation "A" => (integers L)
local notation "B" => (lowIntegers L)
local notation "K" => (Hyperrat L)

/-- All constants except zero act as units on the relative differentials. -/
theorem integer_cotangent {b : A} (hb : b ∈ B) (bn : b ≠ 0) :
    Function.Bijective (fun ω : KaehlerDifferential B A => b • ω) := by
  have mem : (b : K) ∈ smallHeightField L := hb
  have ne : (b : K) ≠ 0 := fun e => bn (Subtype.ext e)
  apply differential_division B hb
  · intro x hx
    change (x : K) ∈ smallHeightField L
    have m : (b : K) * x ∈ smallHeightField L := hx
    simpa [ne] using div_mem m mem
  intro x
  obtain ⟨r,_,rs,q,qi,eq⟩ := low_remainder x.2 b.2 mem ne
  refine ⟨⟨q,qi⟩,?_⟩
  change (x : K) - b.val * q ∈ smallHeightField L
  rwa [eq,add_sub_cancel_right]

/-- The dual over the ring of integer germs vanishes. -/
theorem integer_dual_zero (f : KaehlerDifferential B A →ₗ[A] A) : f = 0 := by
  apply LinearMap.ext
  intro ω
  refine Subtype.ext (no_common_multiple (f ω).2 ?_)
  intro b bi bs bn
  let b' : A := ⟨b,bi⟩
  have ne : b' ≠ 0 := fun h => bn (congrArg Subtype.val h)
  obtain ⟨η,rfl⟩ := (integer_cotangent (b := b') bs ne).surjective ω
  refine ⟨_,(f η).2,?_⟩
  rw [map_smul]
  rfl

/-- Allowing negligible denominators adds only translates by constants. -/
theorem small_denominator_iff {x : K} :
    x ∈ smallDenominatorRing L ↔
      ∃ y ∈ integers L, x - y ∈ smallHeightField L := by
  constructor
  · rintro ⟨b,hb,ne,mem⟩
    have low : b ∈ smallHeightField L := ⟨integers_le_smallDenominatorRing hb.1,hb.2⟩
    obtain ⟨r,_,rs,q,qi,eq⟩ := low_remainder mem hb.1 low ne
    refine ⟨q,qi,?_⟩
    rw [show x-q = r/b from (eq_div_iff ne).mpr (by rw [mul_comm,mul_sub,eq,add_sub_cancel_right])]
    exact div_mem rs low
  rintro ⟨y,hy,h⟩
  have low : x-y ∈ smallDenominatorRing L := h.1
  have m : y ∈ smallDenominatorRing L := integers_le_smallDenominatorRing hy
  simpa using add_mem low m

end ArithmeticLine
