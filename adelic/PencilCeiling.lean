import PencilDivisor

/-!
# The uniform ceiling for distinct slopes

The scalar on the horizontal space is the determinant.
Its index costs the logarithm of the absolute determinant
times the width of the interval, up to a fixed error.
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
theorem pencil_divisor_ceiling :
    ∃ E : ℝ, ∀ p q u s : ℤ, IsCoprime p q → IsCoprime u s → p*s-q*u ≠ 0 →
    ∀ m : ℕ, (X.pairing m).pair (indicator Y(p,q)) (indicator Y(u,s)) -
      Real.log m * dim I ≤ Real.log (p*s-q*u).natAbs * r + E := by
  classical
  let V : X.Presentation ((B).map ((P).mapAlgebraMap F)) :=
    ⟨⟨B,pencil_defined ha hc hd⟩,P,1,rfl⟩
  let W : X.Presentation ((Z).map ((J).mapAlgebraMap F)) :=
    ⟨⟨Z,splitRelation_defined ha hc hd⟩,J,1,rfl⟩
  have hor := ha.inf (hc.sup hd)
  obtain ⟨E,total⟩ := scalar_space_bound (X := X) hor
  refine ⟨2 * (X.η V.A + V.p.hadamardSize - X.η V.kernel) +
    (X.η W.A + W.p.hadamardSize - X.η W.kernel) + E,?_⟩
  intro p q u s left right nz m
  let f := Int.castRingHom (𝓞 F)
  let t := (m : 𝓞 F)
  let T := (divisor t).support
  let d := p*s-q*u
  let row := f d • Id
  have det : algebraMap (𝓞 F) F (f p*f s-f q*f u) ≠ 0 := by
    rw [← _root_.map_mul,← _root_.map_mul,← _root_.map_sub]
    simpa  [f,d] using (show (d : F) ≠ 0 from Int.cast_ne_zero.mpr nz)
  have local_bound (v : HeightOneSpectrum (𝓞 F)) :
      (X.lattices v).pairing.pair (indicator Y(p,q)) (divisor t v • indicator Y(u,s)) ≤
        (divisor t v : ℝ) * dim I +
        (2 * (X.lattices v).index P B + (X.lattices v).index J Z +
          (X.lattices v).index row Hor) := by
    let L := X.lattices v
    have finite : L.HasFiniteIndex ((f p*f s-f q*f u) • Id) Hor :=
      ⟨_,Set.forall_mem_range.mpr (X.truncatedIndex_le ⟨Hor,hor⟩ _ v)⟩
    obtain ⟨bound,cost⟩ := pencil_joint_index L.toIntegralStructure h g (V.hasFiniteIndex v)
      (W.hasFiniteIndex v) (left.map f) (right.map f) det finite
    have low := pair_excess_le_add_index L.toIntegralStructure _ _ (divisor t v) bound
    have det' : algebraMap (𝓞 F) F (f p) * algebraMap (𝓞 F) F (f s) -
        algebraMap (𝓞 F) F (f q) * algebraMap (𝓞 F) F (f u) ≠ 0 := by
      simpa only [_root_.map_sub,_root_.map_mul] using det
    have eq := (pencil_distinct h g ((left.map f).map (algebraMap (𝓞 F) F))
      ((right.map f).map (algebraMap (𝓞 F) F)) det').2
    rw [eq] at low
    have eqd : f p*f s-f q*f u = f d := by simp [d]
    rw [eqd] at cost
    simpa [row,f] using low.trans (add_le_add le_rfl cost)
  have orders : ∑ v ∈ T, v.normalizedLogNorm * (divisor t v : ℝ) = Real.log m := by
    simp [T,t,← normalizedLogAbsNorm_eq_sum_of_subset]
  have sum := Finset.sum_le_sum (s := T) (fun v _ =>
    mul_le_mul_of_nonneg_left (local_bound v) v.normalizedLogNorm_pos.le)
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,orders] at sum
  have coeff : dim Hor = r := by linarith only [(pencil_dimensions h g).1]
  have fee := total d nz T
  rw [coeff] at fee
  rw [X.pair_eq_of_subset (u := t) (s := T) subset_rfl,GlobalLattices.pair]
  simp only [Filtration.pow_unit]
  have twice : ∑ v ∈ T, v.normalizedLogNorm * 2 * (X.lattices v).index P B =
      2 * ∑ v ∈ T, v.normalizedLogNorm * (X.lattices v).index P B := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [twice] at sum
  change _ ≤ Real.log d.natAbs * r + _
  have one : ∑ v ∈ T, v.normalizedLogNorm * (X.lattices v).index P B ≤
      X.η V.A + V.p.hadamardSize - X.η V.kernel := V.sum_mul_index_le _
  have two : ∑ v ∈ T, v.normalizedLogNorm * (X.lattices v).index J Z ≤
      X.η W.A + W.p.hadamardSize - X.η W.kernel := W.sum_mul_index_le _
  change ∑ v ∈ T, v.normalizedLogNorm * (X.lattices v).index row Hor ≤ _ at fee
  linarith only [sum,one,two,fee]

end JetGeometry
