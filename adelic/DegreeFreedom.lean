import DegreeTransport

/-!
# A freedom in the absolute degrees

Adding c times dimension to the auxiliary height satisfies
the declared laws when c is nonnegative. Every box degree
drops by c times dimension. Graph differences stay fixed.
This concerns the fields of an adelic model. The stronger
bounds used to construct one need not survive the change.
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
open Discrete GaussianModel

theorem dim_sum (X : A.M.Sub I) (Y : A.M.Sub J) :
    dim (X.directSum Y) = dim X + dim Y := by
  rw [Sub.directSum,dim_pi,Fintype.sum_bool]
  exact add_comm _ _

def shiftModel (c : ℝ≥0) : AdelicModel F where
  toGaussianModel := A.toGaussianModel
  dense := A.dense
  dist_truncate_sq_le := A.dist_truncate_sq_le
  lattices := A.lattices
  lattice_step_mem_uIcc := A.lattice_step_mem_uIcc
  η X := A.η X + c * dim X.sub
  η_add X Y := by
    rw [A.η_add,show (X.directSum Y).sub = X.sub.directSum Y.sub from rfl,dim_sum]
    ring
  η_infKer_add_le X _ _ p s n := by
    have e : dim (X.infKer p).sub ≤ dim X.sub := dim_mono (Sub.infComap_le_left ..)
    linarith only [A.η_infKer_add_le X p s n,mul_le_mul_of_nonneg_left e c.coe_nonneg]
  η_smul g X := by
    have e : dim (g • X).sub = dim X.sub :=
      (A.action (PartitionProfile.Symmetry.ofLocalPerm g)).dim_app _
    rw [A.η_smul,e]

variable (c : ℝ≥0)
local notation "A₁" => (shiftModel A c)

theorem shifted_degree (X : A.M.Sub I) (D : A.Presentation X) :
    let E : (A₁).Presentation X := ⟨D.A,D.p,D.q,D.map_eq⟩
    E.deg = D.deg - c * dim X := by
  intro E
  have k := dim_map_add_dim_infKer K(D.p) D.A.sub
  rw [D.map_eq] at k
  have r : dim X + dim D.kernel.sub = dim D.A.sub := k
  change A.η D.kernel + c * dim D.kernel.sub + D.index - (A.η D.A + c * dim D.A.sub) -
    Real.log D.q * dim X = _
  rw [Presentation.deg]
  linarith only [congrArg ((c:ℝ) * ·) r]

theorem shifted_box (l : J → ℝ) (h : IsDefinableFrom A.steps U) :
    (A₁).boxDeg l U = A.boxDeg l U - c * dim U := by
  have e := AdelicModel.nonempty_fitsIn (𝒜 := A) h l
  have g := AdelicModel.nonempty_fitsIn (𝒜 := A₁) (S := U) h l
  apply le_antisymm
  · apply ciSup_le
    rintro ⟨D,b⟩
    let E : A.Presentation U := ⟨D.A,D.p,D.q,D.map_eq⟩
    have u : E.FitsIn l := b
    exact (shifted_degree A c U E).le.trans (sub_le_sub u.le_boxDeg le_rfl)
  rw [sub_le_iff_le_add]
  apply ciSup_le
  rintro ⟨D,b⟩
  let E : (A₁).Presentation U := ⟨D.A,D.p,D.q,D.map_eq⟩
  have u : E.FitsIn l := b
  exact sub_le_iff_le_add.mp ((shifted_degree A c U D).symm.le.trans u.le_boxDeg)

theorem shifted_graphs : SameGraphDrops A A₁ := by
  intro I J _ _ _ p d s b
  rw [graph_degree A p d (marked_definable A s) b,
    graph_degree A₁ p d (marked_definable A₁ s) b]
  rfl

theorem shifted_full :
    (A₁).boxDeg 0 (⊤ : (A₁).M.Sub Unit) =
      A.boxDeg 0 (⊤ : A.M.Sub Unit) - c := by
  simpa [dim_top] using! shifted_box A c (U := (⊤ : A.M.Sub Unit)) 0 .top

theorem full_value :
    unitValue A (fun _ : Unit => (0,0)) (0 : Matrix Unit Unit (𝓞 F)) (1 : Matrix Unit Unit (𝓞 F)) =
      A.boxDeg 0 (⊤ : A.M.Sub Unit) := by
  rw [without_equations,marked_free]
  simp

theorem graphs_miss_degree (hc : 0 < c) :
    SameGraphDrops A A₁ ∧ ¬ SameUnitValues A A₁ := by
  refine ⟨shifted_graphs A c,fun h => ?_⟩
  have u := h (fun _ : Unit => (0,0)) (0 : Matrix Unit Unit (𝓞 F)) (1 : Matrix Unit Unit (𝓞 F))
  rw [full_value,full_value,shifted_full A c] at u
  exact (sub_lt_self _ (show (0:ℝ) < c from hc)).ne u.symm

end HeightGeometry.Tower
