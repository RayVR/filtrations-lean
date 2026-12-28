import ImagePair
import SplitRows

/-!
# Contact at a prime of the multiplier

An output has the form t a + d with d in D. If t vanishes
to order i, this lies in the Rees lattice with jump zero
on D and jump −i on its quotient.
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
  {A C D : M.Sub Unit} (h : IsCompl A D) (g : IsCompl A C)

local notation "W" => (splitLift A D C)
local notation "G" => (Sub.directSum A D)
local notation "p₀" => (scaleRow (0 : O))
local notation "p₁" => (scaleRow (1 : O))
variable (t : O) (i : ℕ)
  (ord : algebraMap O R t ∈ (P.ballInterval i).annihilator)
local notation "cost" => ((i : ℝ≥0) • indicator D)

include ord in
theorem divisor_lift :
    scaleRow t ∈ L.reesHom W 0 ((cost).shift (-(i:ℝ))) := by
  let I := (1 : Matrix Unit Unit O)
  let u : Matrix Unit (Unit ⊕ Unit) O := I.fromCols 0
  have split : scaleRow t = t • u + p₀ := by
    ext a b
    cases b <;> simp [scaleRow,u,I,Matrix.fromCols]
  have no : u ∈ L.reesHom W 0 cost := by
    have low : (W).map (u.mapAlgebraMap F) ≤ (cost).step 0 := by
      have base := step_le_step_smul (i : ℝ≥0) (indicator D) 0
      rw [mul_zero,step_indicator,ite_eq_left le_rfl] at base
      exact le_top.trans base
    simpa only [zero_smul,zero_add,neg_zero,shift_zero] using
      L.mem_reesHom_of_map_le (α := 0) low
  have atD : (W).map ((p₀).mapAlgebraMap F) ≤ D := by
    rw [scaleRow_algebra,_root_.map_zero]
    rintro _ hx
    obtain ⟨x,mem,rfl⟩ := Sub.mem_map.mp hx
    rw [scaleRow_apply,zero_smul,zero_add]
    exact (splitLift_mem.mp mem).2.1
  have le : (W).map ((p₀).mapAlgebraMap F) ≤ (cost).step i := by
    have base := step_le_step_smul (i : ℝ≥0) (indicator D) 1
    rw [mul_one,NNReal.coe_natCast,step_indicator,ite_eq_right one_pos.not_ge,ite_eq_left le_rfl] at base
    exact atD.trans base
  have yes : p₀ ∈ L.reesHom W 0 ((cost).shift (-(i:ℝ))) := by
    simpa only [zero_smul,zero_add] using L.mem_reesHom_of_map_le (α := 0) le
  rw [split]
  exact add_mem (L.smul_mem_reesHom no ord) yes

include ord h in
theorem divisor_contact (pos : algebraMap O F t ≠ 0)
    (finite : L.HasFiniteIndex (scaleRow t) W) :
    (i:ℝ) * dim C ≤ L.pairing.pair
      (indicator ((splitScale h _ pos).app C)) cost + L.index (scaleRow t) W := by
  have bound := image_pair L finite (divisor_lift L t i ord)
  rw [scaleRow_algebra,splitLift_scaled h pos,FiltrationPairing.shift_right,mean_indicator,
    one_mul] at bound
  have same : val ((splitScale h _ pos).app C) = dim C := Reduction.dim_app _ _
  rw [same] at bound
  linarith only [bound]

end JetGeometry
