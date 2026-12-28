import FiniteContact

/-!
# Index of a composite

At equal depth, the composite loses at most the sum
of the two losses. For an injective second map,
the reverse inequality holds at the sum of depths.
Both give equality for the full indices.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J : Type} [Fintype I] [Fintype J]

variable {H : Type} [Fintype H] {U : A.M.Sub J}
open AdelicModel Tensor
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)

theorem product_upper (p : Matrix I J (𝓞 F)) (q : Matrix H I (𝓞 F)) (U : A.M.Sub J)
    (n : ℕ) [NeZero n] :
    (L).truncatedIndex (q*p) U n ≤ (L).truncatedIndex p U n +
      (L).truncatedIndex q (U.map K(p)) n := by
  let r := (L).reduction n
  let X := (r.app U).map p
  let Y := r.app (U.map K(p))
  have le : X ≤ Y := r.map_app_le p U
  have h := RankModule.dist_map_le q X Y
  rw [dist_of_le (Sub.map_mono q le),dist_of_le le] at h
  change dim (Y.map q) - dim (X.map q) ≤ dim Y - dim X at h
  unfold X Y r at h
  rw [Sub.map_map,Reduction.dim_app] at h
  have e : K(q*p) = K(q) * K(p) := Matrix.map_mul
  rw [length_image,length_image,length_image,e,← Sub.map_map,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) (Nat.cast_nonneg _)

theorem finite_on (p : Matrix I J (𝓞 F)) (h : IsDefinableFrom A.steps U) :
    (L).HasFiniteIndex p U := ⟨_,Set.forall_mem_range.mpr (A.truncatedIndex_le ⟨U,h⟩ p v)⟩

theorem local_product (p : Matrix I J (𝓞 F)) (q : Matrix H I (𝓞 F))
    (h : IsDefinableFrom A.steps U) (inj : (U.map K(p)).infKer K(q) = ⊥) :
    (L).index (q*p) U = (L).index p U + (L).index q (U.map K(p)) := by
  have bp := finite_on A v p h
  have bq := finite_on A v q (h.map K(p))
  have bt := finite_on A v (q*p) h
  apply le_antisymm
  · apply ciSup_le
    intro n
    apply ((L).truncatedIndex_mono _ _ (Nat.le_succ n)).trans
    exact (product_upper A v p q U (n+1)).trans
      (add_le_add (le_ciSup bp _) (le_ciSup bq _))
  have lim := (tendsto_atTop_ciSup ((L).truncatedIndex_mono _ _) bp).add
    (tendsto_atTop_ciSup ((L).truncatedIndex_mono _ _) bq)
  exact le_of_tendsto' lim fun n =>
    (JetGeometry.truncated_index_comp L p U q inj n n).trans (le_ciSup bt _)

theorem cost_product (p : Matrix I J (𝓞 F)) (q : Matrix H I (𝓞 F))
    (h : IsDefinableFrom A.steps U) (inj : (U.map K(p)).infKer K(q) = ⊥) :
    cost A (q*p) U = cost A p U + cost A q (U.map K(p)) := by
  classical
  unfold cost
  rw [← ((cost_spec A p h).1.tsum_add (cost_spec A q (h.map K(p))).1)]
  exact tsum_congr fun w => by rw [local_product A w p q h inj,mul_add]

end HeightGeometry.Tower
