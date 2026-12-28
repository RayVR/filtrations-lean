import DefinableTransport

/-!
# Transport of every box degree

One direction uses only the map on presentations.
An inverse gives equality on every subspace.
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

theorem PreservesMarks.box_le (hf : PreservesMarks A B f) (hp : SamePairings A B f)
    (prices : ∀ X, B.η (hf.move X) = A.η X)
    {U : A.M.Sub J} (hu : IsDefinableFrom A.steps U) (l : J → ℝ) :
    A.boxDeg l U ≤ B.boxDeg l (f.app U) := by
  have e := AdelicModel.nonempty_fitsIn (𝒜 := A) hu l
  apply ciSup_le
  rintro ⟨D,b⟩
  have eq : (hf.move D.A).sub.map K(D.p) = f.app U :=
    (f.app_map K(D.p) D.A.sub).symm.trans (congrArg (fun x => f.app x) D.map_eq)
  let E : B.Presentation (f.app U) := ⟨hf.move D.A,D.p,D.q,eq⟩
  have k : E.kernel = hf.move D.kernel := (hf.equations ..).symm
  have i : D.index = E.index := hp.index_cost D.p D.A.mem (hf.definable D.A.mem)
  have u : E.FitsIn l := b
  have r : D.deg = E.deg := by
    rw [Presentation.deg,Presentation.deg,k,prices,i,f.dim_app]
    change _ = _ + _ - B.η (hf.move D.A) - Real.log D.q * dim U
    rw [prices]
  exact r.le.trans u.le_boxDeg

theorem price_degrees (hf : PreservesMarks A B f) (hp : SamePairings A B f)
    (hg : PreservesMarks B A g) (hq : SamePairings B A g)
    (prices : ∀ X, B.η (hf.move X) = A.η X) :
    PreservesDegrees A B f := by
  have back (Y) : A.η (hg.move Y) = B.η Y := by rw [← prices,hg.undo hf]
  intro J _ l U
  by_cases hu : IsDefinableFrom A.steps U
  · refine le_antisymm (hf.box_le hp prices hu l) ?_
    exact (hg.box_le hq back (hf.definable hu) l).trans_eq
      (congrArg (A.boxDeg l) (marks_inverse hf hg U))
  have no : ¬ IsDefinableFrom B.steps (f.app U) := by
    intro h
    exact hu (marks_inverse hf hg U ▸ hg.definable h)
  rw [outside l hu,outside l no]

end HeightGeometry.Tower
