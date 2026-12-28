import GraphTail

/-!
# An integral shear between two complements

Use triples (b,a,d) with a + d in C and b in A. The two
outputs are b + d and b + t a + d. Over the coefficient
ring the change b ↦ b + t a is reversible. This remains
true for the image of the two rows after reduction.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix MetricLattice CompleteMetricLattice
namespace JetGeometry
local notation "J" => (Unit ⊕ Unit ⊕ Unit)
variable {O : Type} [CommRing O]

def shearRow (t : O) : Matrix Unit J O := sumRow O + t • secondRow O

theorem shearRow_algebra {F : Type} [CommRing F] [Algebra O F] (t : O) :
    (shearRow t).mapAlgebraMap F = shearRow (algebraMap O F t) := by
  ext i j
  rcases j with (a | a | a) <;> simp [shearRow,secondRow,sumRow]
  rw [Algebra.smul_def,mul_one]

local notation "x₀" x:max => x ∘ Sum.inl
local notation "x₁" x:max => x ∘ Sum.inr ∘ Sum.inl
local notation "x₂" x:max => x ∘ Sum.inr ∘ Sum.inr

theorem shearRow_apply {M : RankModule O} (t : O) (x : J → M.Carrier) :
    (shearRow t).onTuples x = x₀ x + x₂ x + t • (x₁ x) := by
  simp [shearRow,secondRow,sumRow,onTuples_fromCols,Function.comp_assoc]

theorem shear_row_image {M : RankModule O} {A : M.Sub Unit} {S : M.Sub (Unit ⊕ Unit)}
    (inside : (A.directSum S).map (secondRow O) ≤ A) (t : O) :
    (A.directSum S).map (shearRow t) = (A.directSum S).map (sumRow O) := by
  have sum (x : J → M.Carrier) : (sumRow O).onTuples x = x₀ x + x₂ x := by
    simp [sumRow,onTuples_fromCols,Function.comp_assoc]
  have scaled (x : J → M.Carrier) (hx : x ∈ A.directSum S) : t • (x₁ x) ∈ A := by
    have mem : x₁ x ∈ A := inside (Sub.mem_map.mpr ⟨x,hx,by
      simp [secondRow,onTuples_fromCols,Function.comp_assoc]⟩)
    exact scalar_image_le A t (Sub.mem_map.mpr ⟨_,mem,by simp⟩)
  refine Sub.ext fun y => ?_
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Sub.mem_map.mp hy
    obtain ⟨a,b⟩ := Sub.mem_directSum.mp hx
    refine Sub.mem_map.mpr ⟨Sum.elim (x₀ x + t • (x₁ x)) (x ∘ Sum.inr),
      Sub.mem_directSum.mpr ⟨add_mem a (scaled x hx),b⟩,?_⟩
    rw [sum,shearRow_apply]
    exact add_right_comm _ _ _
  intro hy
  obtain ⟨x,hx,rfl⟩ := Sub.mem_map.mp hy
  obtain ⟨a,b⟩ := Sub.mem_directSum.mp hx
  refine Sub.mem_map.mpr ⟨Sum.elim (x₀ x - t • (x₁ x)) (x ∘ Sum.inr),
    Sub.mem_directSum.mpr ⟨sub_mem a (scaled x hx),b⟩,?_⟩
  rw [sum,shearRow_apply]
  change x₀ x - t • (x₁ x) + x₂ x + t • (x₁ x) = x₀ x + x₂ x
  abel

variable {F : Type} [Field F] {M : RankModule F} {A C D : M.Sub Unit}

def shearSource (A C D : M.Sub Unit) : M.Sub J := A.directSum (splitLift A D C)

theorem shear_source_defined {𝒰 : Set (M.Sub Unit)}
    (ha : IsDefinableFrom 𝒰 A) (hc : IsDefinableFrom 𝒰 C) (hd : IsDefinableFrom 𝒰 D) :
    IsDefinableFrom 𝒰 (shearSource A C D) :=
  ha.directSum ((ha.directSum hd).infComap _ hc)

theorem shear_inside : (shearSource A C D).map (secondRow F) ≤ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Sub.mem_map.mp hx
  rw [secondRow_apply]
  exact (splitLift_mem.mp (Sub.mem_directSum.mp hy).2).1

end JetGeometry
