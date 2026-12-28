import IndexProduct

/-!
# Sending presentations through an injective map

Postcomposition adds the full logarithmic index to the
degree of each presentation. The original source and
kernel do not change.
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

theorem cancel_kernel (X : A.M.Sub H) (p : Matrix J H (𝓞 F)) (q : Matrix I J (𝓞 F))
    (inj : (X.map K(p)).infKer K(q) = ⊥) :
    X.infKer K(q*p) = X.infKer K(p) := by
  apply Sub.ext
  intro x
  simp only [Sub.mem_infKer,Matrix.mapAlgebraMap,Matrix.map_mul,onTuples_mul]
  refine ⟨fun ⟨hx,hq⟩ => ⟨hx,?_⟩,fun ⟨hx,hp⟩ => ⟨hx,by rw [hp,_root_.map_zero]⟩⟩
  have z : onTuples K(p) x ∈ (X.map K(p)).infKer K(q) :=
    Sub.mem_infKer.mpr ⟨Sub.mem_map.mpr ⟨x,hx,rfl⟩,hq⟩
  rw [inj,Sub.mem_bot] at z
  exact z

variable (p : Matrix I J (𝓞 F))

theorem push_degree (inj : U.infKer K(p) = ⊥) (D : A.Presentation U) :
    ∃ E : A.Presentation (U.map K(p)), (∀ i, mass (E.p i) = mass ((p * D.p) i)) ∧ E.q = D.q ∧
      E.deg = D.deg + cost A p U := by
  have h : D.A.sub.map K(p * D.p) = U.map K(p) := by
    rw [show K(p * D.p) = K(p) * K(D.p) from Matrix.map_mul,← Sub.map_map,D.map_eq]
  let E : A.Presentation (U.map K(p)) := ⟨D.A,p * D.p,D.q,h⟩
  have e : (D.A.sub.map K(D.p)).infKer K(p) = ⊥ := by rw [D.map_eq,inj]
  have k : E.kernel = D.kernel := GaussianModel.Definable.mk_congr (cancel_kernel A _ _ _ e)
  have i : E.index = D.index + cost A p U := by
    have z := cost_product A D.p p D.A.mem e
    rw [D.map_eq] at z
    exact z
  have r := dim_map_add_dim_infKer K(p) U
  rw [inj,dim_bot,add_zero] at r
  refine ⟨E,fun _ => rfl,rfl,?_⟩
  rw [Presentation.deg,Presentation.deg,k,i,r]
  change A.η D.kernel + (D.index + _) - A.η D.A - Real.log D.q * dim U = _
  ring

end HeightGeometry.Tower
