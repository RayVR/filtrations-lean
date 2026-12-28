import ReducedLift
import UnitRow

/-!
# Comparison at every depth

The same dimension defect works for both projections.
The mean term of the adic flag cancels in their difference.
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
  {t : 𝓞 F} {E : ℝ} (addBound : L.index (scaleRow (1 : 𝓞 F)) (A.directSum D) ≤ E)
  (loss : ∀ m : ℕ+, ((m : ℕ) : ℝ) * (val ((L.reduction m).app (A.directSum D)) -
    val (((L.reduction m).app (A.directSum D)).map (scaleRow t))) ≤ E)
  (pos : (t : F) ≠ 0)
local notation "j" => (splitScale h (t : F) pos)
local notation "φ" => (Reduction.subspaceHom (ι := Unit) (Hom.toReduction j))

variable (n : ℕ+) (S : G.M.Sub Unit) (x : G.M.Filtration)
local notation "red" => (PlaceModule.IntegralStructure.reduction
  (LocalLattices.toIntegralStructure L) (n : ℕ))
local notation "Ξ" => (PlaceModule.adicFiltration (𝓞 F) Unit (LocalLattices.place L) (n : ℕ))

include h finite in
theorem addition_defect :
    ((n : ℕ) : ℝ) * (val ((red).app C) - val (((red).app C).map row)) ≤ K := by
  have full : (C).map ((row).mapAlgebraMap F) = ⊤ := by
    rw [scaleRow_algebra,map_one,← splitLift_top,splitLift_add h]
  have rank : dim C = dim (⊤ : G.M.Sub Unit) := by
    rw [← splitLift_top,splitLift_rank h]
  have index := L.mul_dist_le_index finite n
  rw [full,Reduction.app_top,dist_comm,dist_of_le le_top] at index
  have same : val ((red).app C) = val (⊤ : (L.place.adicQuotient (𝓞 F) n).Sub Unit) := by
    change dim ((red).app C) = dim _
    simp only [Reduction.dim_app,rank,dim_top]
  rwa [same]

include h finite addBound loss in
theorem row_projection (b : x.IsBounded n) :
    |⟪indicator ((red).app ((j).app S)),L.reesFiltration (x.map φ) n⟫ -
      ⟪indicator ((red).app S),L.reesFiltration x n⟫| ≤ 8 * E := by
  have defect := (addition_defect L h finite n).trans addBound
  have other := loss n
  let e : MetricLatticeHom (G.M.Sub Unit) (G.M.Sub Unit) :=
    ⟨BoundedOrderHom.id _,fun _ => rfl⟩
  have left := reduce_through_row L.toIntegralStructure h n S x row defect e
    (fun U => by rw [scaleRow_algebra,map_one,splitLift_add h]; rfl) b
  have right := reduce_through_row L.toIntegralStructure h n S x (scaleRow t) other φ
    (fun U => by rw [scaleRow_algebra,splitLift_scaled h pos]; rfl) b
  have identity : x.map e = x := RealFiltration.ext fun _ => rfl
  rw [identity] at left
  rw [abs_sub_comm] at right
  refine (abs_sub_le _ _ _).trans ((add_le_add right left).trans ?_)
  linarith

include h finite addBound loss in
theorem row_level (b : x.IsBounded n) :
    |(⟪(indicator ((j).app S)).map (red).subspaceHom,L.reesFiltration (x.map φ) n⟫ -
       ⟪(indicator ((j).app S)).map (red).subspaceHom,Ξ⟫) -
      (⟪(indicator S).map (red).subspaceHom,L.reesFiltration x n⟫ -
       ⟪(indicator S).map (red).subspaceHom,Ξ⟫)| ≤ 8 * E := by
  have same : ⟪(indicator ((j).app S)).map (red).subspaceHom,Ξ⟫ =
      ⟪(indicator S).map (red).subspaceHom,Ξ⟫ := by
    rw [L.inner_map_adicFiltration,L.inner_map_adicFiltration,mean_indicator,mean_indicator]
    exact congrArg (_ * ·) ((j).dim_app S)
  rw [same,sub_sub_sub_cancel_right,RealFiltration.map_indicator,RealFiltration.map_indicator]
  exact row_projection L h finite addBound loss pos n S x b

end JetGeometry
