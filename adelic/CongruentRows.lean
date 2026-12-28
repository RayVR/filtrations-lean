import UnitProjection
import RayDistance

/-!
# A bound on the distance between reductions

At a depth where t equals one, the reduced lift has
the same image under both rows. Each image has
codimension at most the index divided by that depth.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix PlaceModule
  RealFiltration MetricLattice CatZeroCone Filter Topology
open scoped RealInnerProductSpace NNReal
namespace JetGeometry

variable {F : Type} [Field F] {G : GaussianModel F}
  {v : HeightOneSpectrum (𝓞 F)} (L : LocalLattices G v)
  {A D : G.M.Sub Unit} (h : IsCompl A D)

local notation "row" => (scaleRow (1 : 𝓞 F))
local notation "C" => (Sub.directSum A D)
local notation "K" => (PlaceModule.IntegralStructure.index (LocalLattices.toIntegralStructure L)
  row C)
variable (finite : L.HasFiniteIndex (scaleRow (1 : 𝓞 F)) (A.directSum D))
  {t : 𝓞 F} (pos : (t : F) ≠ 0)
local notation "j" => (splitScale h (t : F) pos)
local notation "φ" => (Reduction.subspaceHom (ι := Unit) (Hom.toReduction j))
variable (n : ℕ+) (S : G.M.Sub Unit)
local notation "red" => (PlaceModule.IntegralStructure.reduction
  (LocalLattices.toIntegralStructure L) (n : ℕ))

include L in
private theorem same_rows (cong : 1 - t ∈ v.asIdeal ^ (n : ℕ))
    (U : (L.place.adicQuotient (𝓞 F) n).Sub (Unit ⊕ Unit)) :
    U.map (scaleRow t) = U.map row := by
  let I := (L.place.ballInterval n).annihilator
  let ℓ := algebraMap (𝓞 F) (_ ⧸ I)
  have one : ℓ t = 1 := by
    have zero : ℓ (1-t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (L.pow_le_annihilator n cong)
    rw [map_sub,map_one] at zero
    exact (sub_eq_zero.mp zero).symm
  let W := scaleRow (1 : 𝓞 (AlgebraicClosure F))
  have eq (a : 𝓞 F) (ha : ℓ a = 1) :
      (scaleRow a).map ℓ = W.map (Ideal.Quotient.mk I) := by
    ext i u
    cases i
    cases u <;> simp [W,scaleRow,fromCols,ha]
  let Z := (⊥ : (L.place.adicQuotient (𝓞 F) n).Sub Unit)
  have l := Subquotient.coe_mapSup (A := U) (B := Z) (eq t one)
  have r := Subquotient.coe_mapSup (A := U) (B := Z) (eq 1 (map_one _))
  exact Subtype.ext (l.trans r.symm)

include finite in
theorem congruent_rows (cong : 1 - t ∈ v.asIdeal ^ (n : ℕ)) :
    (n : ℝ) * dist ((red).app S) ((red).app ((j).app S)) ≤ 2 * K := by
  let U := (red).app (splitLift A D S)
  have inside : U ≤ (red).app C :=
    (red).isLax.monotone ((splitLift_mono le_top).trans_eq splitLift_top)
  have left : U.map row ≤ (red).app S := by
    have le := (red).map_app_le row (splitLift A D S)
    rw [scaleRow_algebra,map_one,splitLift_add h] at le
    exact le
  have right : U.map row ≤ (red).app ((j).app S) := by
    have le := (red).map_app_le (scaleRow t) (splitLift A D S)
    rw [scaleRow_algebra,splitLift_scaled h pos] at le
    rw [← same_rows L n cong U]
    exact le
  have bound : (n : ℝ) * (dim U - dim (U.map row)) ≤ K :=
    (mul_le_mul_of_nonneg_left (row_defect row inside) (by positivity)).trans
      (addition_defect L h finite n)
  have r : dim U = dim S := ((red).dim_app _).trans (splitLift_rank h S)
  have eq (T : G.M.Sub Unit) (incl : U.map row ≤ (red).app T) (rank : dim T = dim S) :
      dist (U.map row) ((red).app T) = dim U - dim (U.map row) := by
    rw [dist_of_le incl,r,← rank]
    exact congrArg (· - dim (U.map row)) ((red).dim_app T)
  have d := dist_triangle ((red).app S) (U.map row) ((red).app ((j).app S))
  rw [dist_comm _ (U.map row),eq S left rfl,eq _ right ((j).dim_app S)] at d
  apply (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (n : ℝ))).trans
  rw [mul_add,two_mul]
  exact add_le_add bound bound

include finite in
theorem congruent_layers (d : ℕ+) (cong : 1 - t ∈ v.asIdeal ^ ((d : ℕ) * (n : ℕ))) :
    (d : ℝ) * (n : ℝ) * dist ((red).app S) ((red).app ((j).app S)) ≤ 2 * K := by
  have big := congruent_rows L h finite pos (d*n) S cong
  have lift := ray_distance_mul (L.isRay S) (L.isRay ((j).app S)) d n
  have metric (m : ℕ+) : (m : ℝ) *
      dist ((L.reduction m).app S) ((L.reduction m).app ((j).app S)) =
        dist (L.lattice S m) (L.lattice ((j).app S) m) :=
    (Subquotient.dist_coe ((L.reduction m).app S) ((L.reduction m).app ((j).app S))).symm
  rw [mul_assoc,metric]
  rw [metric] at big
  exact lift.trans big

end JetGeometry
