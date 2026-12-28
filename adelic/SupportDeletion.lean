import CoordinateDeletion

/-!
# Sparse source vectors and the relation between two presentations

In the source of the intersection presentation, the two
outputs are negatives of each other. To produce a nonzero
output both blocks must therefore contribute. To avoid a
set of coordinates it suffices to avoid it in each block.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter
  Topology Discrete GaussianModel AdelicModel
open Tensor (mass mass_nonneg)
open scoped House

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : AdelicModel F} {S : A.M.Sub ι} {l : ι → ℝ}

/-- Every vector supported on at most k coordinates maps to zero. -/
def VanishesOnSupports (P : A.Presentation S) (k : ℕ) : Prop :=
  ∀ T : Finset P.A.ι, T.card ≤ k → ∀ x ∈ P.A.sub, (∀ i ∉ T, x i = 0) →
    (P.p.mapAlgebraMap F).onTuples x = 0

theorem empty_support (P : A.Presentation S) : VanishesOnSupports P 0 := by
  intro T small x _ hx
  have eq : x = 0 := funext fun i => hx i (by
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero small)])
  rw [eq,map_zero]

section
variable {P Q : A.Presentation S} {k m : ℕ}
  (image : ((P.A.directSum Q.A).infKer (P.p.fromCols Q.p)).sub.map
    ((P.p.fromCols (0 : Matrix ι Q.A.ι (𝓞 F))).mapAlgebraMap F) = S)

local notation "Z" => (AdelicModel.Presentation.mk (𝒜 := A) (S := S)
  (GaussianModel.Definable.infKer (GaussianModel.Definable.directSum P.A Q.A)
    (Matrix.fromCols P.p Q.p)) (Matrix.fromCols P.p 0) P.q image)

/-- Taking the intersection preserves a common deletion bound. -/
theorem intersection_deletion (left : SurvivesDeletion P k) (right : SurvivesDeletion Q k) :
    SurvivesDeletion Z k := by
  intro T small v hv
  change Finset (P.A.ι ⊕ Q.A.ι) at T
  obtain ⟨x,hx,out,a⟩ := left T.toLeft (Finset.card_toLeft_le.trans small) v hv
  obtain ⟨y,hy,neg,b⟩ := right T.toRight (Finset.card_toRight_le.trans small) (-v) (neg_mem hv)
  refine ⟨Sum.elim x y,Sub.mem_infKer.mpr ⟨by simp [hx,hy],?_⟩,?_,?_⟩
  · simp [fromCols_map,onTuples_fromCols,out,neg]
  · simp [fromCols_map,onTuples_fromCols,out]
  rintro (i|j) hi
  · exact a _ (Finset.mem_toLeft.mpr hi)
  exact b _ (Finset.mem_toRight.mpr hi)

/-- Minimum support sizes for a nonzero output add. -/
theorem intersection_support (left : VanishesOnSupports P k) (right : VanishesOnSupports Q m) :
    VanishesOnSupports Z (k+m+1) := by
  intro T small x hx zero
  change Finset (P.A.ι ⊕ Q.A.ι) at T
  obtain ⟨both,relation⟩ := Sub.mem_infKer.mp hx
  obtain ⟨a,b⟩ := Sub.mem_directSum.mp both
  change ((P.p.fromCols (0 : Matrix ι Q.A.ι (𝓞 F))).mapAlgebraMap F).onTuples x = 0
  simp [fromCols_map,onTuples_fromCols]
  by_cases few : T.toLeft.card ≤ k
  · exact left _ few _ a fun i hi => zero _ (mt Finset.mem_toLeft.mpr hi)
  have other : T.toRight.card ≤ m := by
    have sum : T.toLeft.card + T.toRight.card = T.card := Finset.card_toLeft_add_card_toRight
    omega
  have vanish := right _ other _ b fun j hj => zero _ (mt Finset.mem_toRight.mpr hj)
  simpa [fromCols_map,onTuples_fromCols,vanish] using relation

end
end JetGeometry
