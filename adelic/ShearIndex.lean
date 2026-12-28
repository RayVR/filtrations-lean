import ShearGraph

/-!
# An index bound for both projections

At each place the bound is the tail of a single fixed
index. An integral shear of high order at that place
has a small tail, uniformly in the size of its coefficient.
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
local notation "W" => (shearSource A C D)
local notation "t₀" => (sumRow O)
local notation "id₁" => (1 : Matrix Unit Unit O)
local notation "pr₁" => (Matrix.fromCols id₁ (0 : Matrix Unit Unit O))
local notation "pr₂" => (Matrix.fromCols (0 : Matrix Unit Unit O) id₁)
local notation "G(" t ")" => (Sub.map (Matrix.fromRows (sumRow F) (shearRow t)) W)

theorem shear_truncated_index (t : O) (m : ℕ+) :
    L.truncatedIndex (shearRow t) W m = L.truncatedIndex t₀ W m := by
  rw [row_index_eq,row_index_eq,shearRow_algebra,
    show (t₀).mapAlgebraMap F = sumRow F by simp [sumRow,fromCols_map],
    show (W).map (shearRow (algebraMap O F t)) = (W).map (sumRow F) from
      shear_row_image shear_inside _]
  let π := L.reduction m
  have le : (π.app W).map (secondRow O) ≤ π.app A := by
    refine le_trans (show _ ≤ π.app ((W).map ((secondRow O).mapAlgebraMap F)) from
      π.map_app_le (secondRow O) W) ?_
    rw [show (secondRow O).mapAlgebraMap F = secondRow F by simp [secondRow,fromCols_map]]
    exact π.isLax.monotone shear_inside
  have red : π.app W = (π.app A).directSum (π.app (splitLift A D C)) :=
    π.isLax.map_directSum _ _
  rw [red] at le ⊢
  rw [shear_row_image le]

variable (finite : L.HasFiniteIndex (sumRow O) (shearSource A C D))

include finite in
theorem shear_index_le (t : O) :
    L.HasFiniteIndex (shearRow t) W ∧ L.index (shearRow t) W ≤ L.index t₀ W := by
  apply row_index_le
  intro m
  rw [shear_truncated_index]
  exact le_ciSup finite _

theorem projection_kernel {V : M.Sub (Unit ⊕ Unit)} (rank : dim V = 1)
    {p : Matrix Unit (Unit ⊕ Unit) F} (onto : V.map p = ⊤) : V.infKer p = ⊥ := by
  have rk := dim_map_add_dim_infKer p V
  rw [onto,dim_top,Fintype.card_unit,Nat.cast_one,rank] at rk
  exact (eq_of_le_of_val_le bot_le
    (by rw [show val (⊥ : M.Sub (Unit ⊕ Unit)) = 0 from dim_bot]; linarith only [rk])).symm

include h g finite in
theorem shear_tail (t : O) (n : ℕ) (deep : algebraMap O R t ∈ (P.ballInterval n).annihilator) :
    let V := G(algebraMap O F t)
    let E := L.index t₀ W - L.truncatedIndex t₀ W n
    (L.HasFiniteIndex pr₁ V ∧ L.index pr₁ V ≤ E) ∧
    (L.HasFiniteIndex pr₂ V ∧ L.index pr₂ V ≤ E) := by
  intro V E
  let J := (t₀).fromRows (shearRow t)
  have eq : (W).map (J.mapAlgebraMap F) = V := by
    unfold J V
    rw [show ((t₀).fromRows (shearRow t)).mapAlgebraMap F =
      ((t₀).mapAlgebraMap F).fromRows ((shearRow t).mapAlgebraMap F) from fromRows_map ..,
      shearRow_algebra,show (t₀).mapAlgebraMap F = sumRow F by simp [sumRow,fromCols_map]]
  have small : L.truncatedIndex J W n = L.truncatedIndex t₀ W n := by
    refine truncated_graph_eq L W n ?_ ?_
    · rw [show (t₀).mapAlgebraMap F = sumRow F by simp [sumRow,fromCols_map]]
      exact shear_source_kernel h g
    refine (P.ballInterval n).mem_hom_of_map_eq_zero (A := ⊤) (B := ⊥) ?_
    ext i j
    rcases j with (a | a | a) <;>
      simp [shearRow,sumRow,secondRow,Ideal.Quotient.eq_zero_iff_mem.mpr deep]
  obtain ⟨rank,left,right⟩ := shear_graph h g (algebraMap O F t)
  have use (p : Matrix Unit (Unit ⊕ Unit) O) (surj : V.map (p.mapAlgebraMap F) = ⊤)
      (fin : L.HasFiniteIndex (p*J) W) (le : L.index (p*J) W ≤ L.index t₀ W) :
      L.HasFiniteIndex p V ∧ L.index p V ≤ E := by
    have ker : ((W).map (J.mapAlgebraMap F)).infKer (p.mapAlgebraMap F) = ⊥ := by
      rw [eq]
      exact projection_kernel rank surj
    have bd := graph_index_tail L W n p ker fin
    rw [eq,small] at bd
    exact ⟨bd.1,bd.2.trans (sub_le_sub le le_rfl)⟩
  constructor
  · have lp : pr₁ * J = t₀ := by simp [J,fromCols_mul_fromRows]
    apply use
    · simpa [fromCols_map] using left
    · rwa [lp]
    rw [lp]
  have rp : pr₂ * J = shearRow t := by simp [J,fromCols_mul_fromRows]
  apply use
  · simpa [fromCols_map] using right
  · rw [rp]
    exact (shear_index_le L finite t).1
  rw [rp]
  exact (shear_index_le L finite t).2

end JetGeometry
