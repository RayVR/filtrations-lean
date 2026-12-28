import GainGeometry
import ReesTransport
import RealizedPrices

/-!
# Move definable subspaces and their prices

The marked map preserves each individual index,
even before the sum over all places. It commutes
with equations and with a local permutation.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set Discrete GaussianModel
  GaussianModel.Definable AdelicModel
open scoped NNReal House
namespace HeightGeometry.Tower

variable {F : Type} [Field F] [NumberField F] {A B : AdelicModel F}
  {f : A.M.Hom B.M} {g : B.M.Hom A.M}
  (hf : PreservesMarks A B f) (hp : SamePairings A B f)
  (hg : PreservesMarks B A g) (hq : SamePairings B A g)
  {I J : Type} [Fintype I] [Fintype J]
  (X : A.toGaussianModel.Definable) (Y : B.toGaussianModel.Definable)
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "D(" A ")" => (GaussianModel.Definable (AdelicModel.toGaussianModel A))

def PreservesMarks.move (hf : PreservesMarks A B f) (X : D(A)) : D(B) :=
  ⟨f.app X.sub,hf.definable X.mem⟩

theorem PreservesMarks.undo (hf : PreservesMarks A B f)
    (hg : PreservesMarks B A g) (X : D(A)) :
    hg.move (hf.move X) = X :=
  GaussianModel.Definable.mk_congr (marks_inverse hf hg X.sub)

theorem PreservesMarks.sum (hf : PreservesMarks A B f) (X Z : D(A)) :
    hf.move (X.directSum Z) = (hf.move X).directSum (hf.move Z) :=
  GaussianModel.Definable.mk_congr (f.isLax.map_directSum ..)

theorem PreservesMarks.equations (hf : PreservesMarks A B f)
    (X : D(A)) (p : Matrix I X.ι (𝓞 F)) :
    hf.move (X.infKer p) = (hf.move X).infKer p :=
  GaussianModel.Definable.mk_congr (f.app_infKer ..)

theorem PreservesMarks.permute (hf : PreservesMarks A B f) (X : D(A)) (u : LocalPerm) :
    hf.move (u • X) = u • (hf.move X) :=
  GaussianModel.Definable.mk_congr (hf.symmetry (.ofLocalPerm u) X.sub)

theorem SamePairings.finite_index (hp : SamePairings A B f) (s n)
    (p : Matrix I J (𝓞 F)) (U : A.M.Sub J) :
    A.lattices.index s n p U = B.lattices.index s n p (f.app U) := by
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : n = 0
  · rw [h,zero_length,zero_length]
  let : NeZero n := ⟨h⟩
  rw [SameTotals.indices v (n := n) (SamePairings.totals hp) p U]

end HeightGeometry.Tower
