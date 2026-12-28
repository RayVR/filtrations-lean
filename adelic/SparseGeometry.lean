import IntegerAlphabet
import SparseMaximum
import GainGeometry

/-!
# Three terms per equation suffice

Use only tests with a common finite maximum. Equality of those
maxima determines all admissible arithmetic sweeps on the marked
geometry, even for dense matrices with any integral coefficients.
-/

noncomputable section
open NumberField ValuedModule RankModule Gaussian Discrete Filter Topology
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] {S : Set (𝓞 F)}
  {A B : AdelicModel F}

def SameMaxima (S : Set (𝓞 F)) (A B : AdelicModel F) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F))
    (_ : Function.Surjective p.mulVec) (_ : RowWidth S 3 p) (g : J → LocalPerm)
    (z : J → (Site →₀ ℝ) × ℝ) (d : ℕ+),
    totalGain A p g z = ENNReal.ofReal (sweepGain A p g z d d) →
    totalGain B p g z = ENNReal.ofReal (sweepGain B p g z d d) →
    totalGain A p g z = totalGain B p g z

theorem maxima_iff_geometry (hs : 1 ∈ S) (gen : AddSubgroup.closure S = ⊤) :
    SameMaxima S A B ↔ ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f := by
  refine ⟨fun h => ?_,?_⟩
  case refine_2 =>
    intro e I J _ _ p o _ g z _ _ _
    exact gains_iff_geometry.mpr e p o g z
  apply geometry_from_products
  intro w
  apply ranks_from_windows
  intro I J _ _ p s n _
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨K,R,_,_,Q,g,z,d,o,r,u⟩ :=
    sparse_maximum w p s (n := n) hs gen (show t ≤ (0:ℝ) from le_of_lt ht)
  obtain ⟨la,ea,ma⟩ := u A
  obtain ⟨lb,eb,mb⟩ := u B
  have e := h Q o r g z d (by rw [ea,ma]) (by rw [eb,mb])
  rw [ma,mb] at e
  exact (ENNReal.ofReal_eq_ofReal_iff la lb).mp e

theorem finite_tests_iff_sweeps (F : Type) [Field F] [NumberField F] :
    ∃ S : Set (𝓞 F), S.Finite ∧ ∀ A B : AdelicModel F, SameMaxima S A B ↔ SameSweeps A B := by
  obtain ⟨S,f,hs,gen⟩ := finite_coefficients F
  exact ⟨S,f,fun _ _ => (maxima_iff_geometry hs gen).trans sweeps_iff_geometry.symm⟩

theorem incidence_geometry (A B : AdelicModel ℚ) :
    SameMaxima {1} A B ↔ ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f :=
  maxima_iff_geometry (Set.mem_singleton _) one_generates

end HeightGeometry.Tower
