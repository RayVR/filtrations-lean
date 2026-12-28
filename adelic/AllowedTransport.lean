import DefinableTransport

/-!
# The full set of admissible auxiliary heights

Preserve the stronger conditions used in the existence
proof. The reduced list of axioms for an adelic model
does not include all these conditions.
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

theorem PreservesMarks.map_step (hf : PreservesMarks A B f) {S : A.M.Sub Unit}
    (h : S ∈ A.steps) : f.app S ∈ B.steps := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t,(hf t).symm⟩

theorem PreservesMarks.builds (hf : PreservesMarks A B f) (hp : SamePairings A B f)
    {X Z : D(A)} {c : ℝ} (h : A.lattices.Builds X Z c) :
    B.lattices.Builds (hf.move X) (hf.move Z) c := by
  induction h with
  | @box I _ X U =>
    let V : I → B.steps := fun i => ⟨_,hf.map_step (U i).property⟩
    have e : hf.move (GaussianModel.Definable.box U) = GaussianModel.Definable.box V :=
      GaussianModel.Definable.mk_congr (f.isLax.map_box _)
    rw [hf.sum,e]
    exact .box V
  | @infKer I _ X p s n =>
    rw [hf.equations,hp.finite_index]
    exact GlobalLattices.Builds.infKer (B := hf.move X) (L := B.lattices) p s n
  | @map X Y v e =>
    apply GlobalLattices.Builds.map (L := B.lattices) v
    exact (congrArg (fun S => f.app S) e).trans (f.app_map ..)
  | trans _ _ l r => exact .trans l r

theorem PreservesMarks.prices (hf : PreservesMarks A B f) (hp : SamePairings A B f)
    {η : D(B) → ℝ} (h : Prices.Allowed B.lattices η) :
    Prices.Allowed A.lattices (η ∘ hf.move) := by
  refine ⟨fun _ _ _ e => h.1 _ _ _ (hf.builds hp e),?_,?_⟩
  · intro X Z
    simp only [Function.comp_apply,hf.sum,h.2.1]
  intro u X
  simp only [Function.comp_apply,hf.permute,h.2.2]

theorem price_correspondence (hf : PreservesMarks A B f) (hp : SamePairings A B f)
    (hg : PreservesMarks B A g) (hq : SamePairings B A g) :
    ∃ e : {a // Prices.Allowed A.lattices a} ≃ {b // Prices.Allowed B.lattices b},
      ∀ a X, (e a).val (hf.move X) = a.val X := by
  let e : {a // Prices.Allowed A.lattices a} ≃ {b // Prices.Allowed B.lattices b} :=
    ⟨fun a => ⟨_,hg.prices hq a.property⟩,fun b => ⟨_,hf.prices hp b.property⟩,
      fun a => Subtype.ext (funext fun X => by
        change a.val (hg.move (hf.move X)) = _
        rw [hf.undo hg]),
      fun b => Subtype.ext (funext fun X => by
        change b.val (hf.move (hg.move X)) = _
        rw [hg.undo hf])⟩
  refine ⟨e,fun a X => ?_⟩
  change a.val (hg.move (hf.move X)) = _
  rw [hf.undo hg]

end HeightGeometry.Tower
