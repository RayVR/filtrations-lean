import PencilContact
import ScalarSpace

/-!
# The lower bound over the support of a divisor

The same two presentations control the sum of the errors
for every pair of primitive columns. No assumption on the
cardinality of the prime support is necessary.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
variable {A C D : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)

local notation "B" => (pencilSource A C D)
local notation "Z" => (splitRelation A C D)
local notation "Hor" => (A ⊓ (C ⊔ D))
local notation "I" => (C ⊓ D)
local notation "Y(" a "," b ")" => (pencilSpace A C D (a : F) (b : F))
local notation "Id" => (1 : Matrix Unit Unit (𝓞 F))
local notation "P" => (secondRow (𝓞 F))
local notation "J" => (sumRow (𝓞 F))
local notation "r" => (dim C - dim I)

include ha hc hd h g in
theorem pencil_divisor_contact :
    ∃ E : ℝ, ∀ p q u s : ℤ, IsCoprime p q → IsCoprime u s →
    ∀ m : ℕ, m ∣ (p*s-q*u).natAbs →
      Real.log m * dim C ≤ (X.pairing m).pair (indicator Y(p,q)) (indicator Y(u,s)) + E := by
  classical
  let V : X.Presentation ((B).map ((P).mapAlgebraMap F)) :=
    ⟨⟨B,pencil_defined ha hc hd⟩,P,1,rfl⟩
  let W : X.Presentation ((Z).map ((J).mapAlgebraMap F)) :=
    ⟨⟨Z,splitRelation_defined ha hc hd⟩,J,1,rfl⟩
  refine ⟨X.η V.A + V.p.hadamardSize - X.η V.kernel +
    (X.η W.A + W.p.hadamardSize - X.η W.kernel),?_⟩
  intro p q u s left right m dvd
  let f := Int.castRingHom (𝓞 F)
  let t := (m : 𝓞 F)
  let T := (divisor t).support
  have local_bound (v : HeightOneSpectrum (𝓞 F)) :
      (divisor t v : ℝ) * dim C ≤
      (X.lattices v).pairing.pair (indicator Y(p,q)) (divisor t v • indicator Y(u,s)) +
        ((X.lattices v).index P B + (X.lattices v).index J Z) := by
    let L := X.lattices v
    obtain ⟨i,ord,mem⟩ := exists_divisor_eq t v
    have divides : (m : ℤ) ∣ p*s-q*u := Int.natAbs_dvd_natAbs.mp (by simpa using dvd)
    have good : f p * f s - f q * f u ∈ v.asIdeal ^ i := by
      obtain ⟨a,eq⟩ := divides
      rw [← _root_.map_mul,← _root_.map_mul,← _root_.map_sub,eq,_root_.map_mul]
      exact Ideal.mul_mem_right _ _ (by simpa [f] using mem)
    have hit := pencil_contact L.toIntegralStructure h g (V.hasFiniteIndex v)
      (W.hasFiniteIndex v) (left.map f) (right.map f) i (L.pow_le_annihilator _ good)
    rw [ord]
    simpa [f] using hit
  have orders : ∑ v ∈ T, v.normalizedLogNorm * (divisor t v : ℝ) = Real.log m := by
    simp [T,t,← normalizedLogAbsNorm_eq_sum_of_subset]
  rw [← orders,Finset.sum_mul,X.pair_eq_of_subset (u := t) (s := T) subset_rfl,
    GlobalLattices.pair]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add
    (V.sum_mul_index_le T) (W.sum_mul_index_le T)))
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [Filtration.pow_unit,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (local_bound v) v.normalizedLogNorm_pos.le

end JetGeometry
