import PencilSum
import ImagePair

/-!
# Contact at a divisor of the determinant

A Bezout identity writes the first row as the sum of a
multiple of the determinant and two rows with image in the
second subspace. This gives a lower bound at each prime.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix
  PlaceModule PlaceModule.IntegralStructure MetricLattice CompleteMetricLattice
  CatZeroCone FiltrationPairing Filter Topology
open scoped RealInnerProductSpace NNReal
namespace JetGeometry

variable {O F R : Type} [CommRing O] [Field F] [Algebra O F] [CommRing R] [Algebra O R]
  {M : RankModule F} {P : PlaceModule R} (L : P.IntegralStructure O M)
  {ι : Type} [Fintype ι]
variable {A C D : M.Sub Unit} (h : IsCompl A D) (g : IsCompl A C)
  {p q u s : O}
local notation "B" => (pencilSource A C D)
local notation "Z" => (splitRelation A C D)
local notation "Hor" => (A ⊓ (C ⊔ D))
local notation "I" => (C ⊓ D)
local notation "ιf" => (algebraMap O F)
local notation "Y(" a "," b ")" => (pencilSpace A C D (ιf a) (ιf b))
local notation "Id" => (1 : Matrix Unit Unit O)
local notation "plus" => (Matrix.fromCols Id Id)

theorem pencil_bezout (a b : O) (one : a*u+b*s=1) (p q : O) :
    pencilRow p q = (p*s-q*u) • (pencilRow b (-a) - firstRow O) +
      ((p*a+q*b) • pencilRow u s + (1-(p*a+q*b)) • firstRow O) := by
  ext i j
  rcases j with (k | k | k) <;> simp [pencilRow,firstRow]
  · linear_combination -p * one
  · linear_combination -q * one

theorem pencil_rees (right : IsCoprime u s) (i : ℕ)
    (ord : algebraMap O R (p*s-q*u) ∈ (P.ballInterval i).annihilator) :
    pencilRow p q ∈ L.reesHom B 0 (((i : ℝ≥0) • indicator Y(u,s)).shift (-(i:ℝ))) := by
  obtain ⟨a,b,one⟩ := right
  let K := (i : ℝ≥0) • indicator Y(u,s)
  have low (t : Matrix Unit (Unit ⊕ Unit ⊕ Unit) O) : t ∈ L.reesHom B 0 K := by
    have le : (B).map (t.mapAlgebraMap F) ≤ K.step 0 := by
      have base := step_le_step_smul (i : ℝ≥0) (indicator Y(u,s)) 0
      rw [mul_zero,step_indicator,ite_eq_left le_rfl] at base
      exact le_top.trans base
    simpa only [zero_smul,zero_add,neg_zero,shift_zero] using
      L.mem_reesHom_of_map_le (α := 0) le
  have high (t : Matrix Unit (Unit ⊕ Unit ⊕ Unit) O)
      (good : (B).map (t.mapAlgebraMap F) ≤ Y(u,s)) :
      t ∈ L.reesHom B 0 (K.shift (-(i:ℝ))) := by
    have le : (B).map (t.mapAlgebraMap F) ≤ K.step i := by
      have base := step_le_step_smul (i : ℝ≥0) (indicator Y(u,s)) 1
      rw [mul_one,NNReal.coe_natCast,step_indicator,ite_eq_right one_pos.not_ge,
        ite_eq_left le_rfl] at base
      exact good.trans base
    simpa only [zero_smul,zero_add] using L.mem_reesHom_of_map_le (α := 0) le
  rw [pencil_bezout a b one p q]
  refine add_mem (L.smul_mem_reesHom (low _) ord) (add_mem
    (Submodule.smul_mem _ _ (high _ ?_)) (Submodule.smul_mem _ _ (high _ ?_)))
  · rw [pencilRow_algebra]
    exact le_rfl
  apply le_trans _ (pencil_interval _ _).1
  rw [show (firstRow O).mapAlgebraMap F = firstRow F by simp [firstRow,fromCols_map]]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Sub.mem_map.mp hx
  rw [firstRow_apply]
  exact (Sub.mem_directSum.mp hz).1

variable (projFin : L.HasFiniteIndex (secondRow O) (pencilSource A C D))
  (outFin : L.HasFiniteIndex (sumRow O) (splitRelation A C D))

include h g projFin outFin in
theorem pencil_contact (left : IsCoprime p q) (right : IsCoprime u s) (i : ℕ)
    (ord : algebraMap O R (p*s-q*u) ∈ (P.ballInterval i).annihilator) :
    (i:ℝ) * dim C ≤ L.pairing.pair (indicator Y(p,q)) ((i:ℝ≥0) • indicator Y(u,s)) +
      (L.index (secondRow O) B + L.index (sumRow O) Z) := by
  obtain ⟨fin,cost⟩ := pencil_single_index L h g projFin outFin left
  have bound := image_pair L fin (pencil_rees L right i ord)
  rw [pencilRow_algebra,FiltrationPairing.shift_right,mean_indicator,one_mul] at bound
  have same : val ((B).map (pencilRow (ιf p) (ιf q))) = dim C :=
    pencil_rank h g (left.map ιf)
  rw [same] at bound
  unfold pencilSpace at bound ⊢
  linarith only [cost,bound]

end JetGeometry
