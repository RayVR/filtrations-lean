import UnitGeometry

/-!
# Filtrations, symmetries, heights and adelic degrees

The isometry on marked steps takes each whole filtration
to its counterpart. It intertwines the symmetries and
preserves both parts of an adelic degree.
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
variable (B : AdelicModel F) {V : B.M.Sub J} (f : A.M.Hom B.M)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)

variable {A B f}

theorem PreservesMarks.filtration (h : PreservesMarks A B f) (x : Discrete.PartitionProfile) :
    (A.filtration x).map f.subspaceHom = B.filtration x :=
  RealFiltration.ext fun a => h (x,a)

theorem act_mark (A : AdelicModel F) (g : Discrete.PartitionProfile.Symmetry) (p : Mark) :
    (A.action g).app (mark A p) = mark A (g • p.1,p.2) := by
  unfold mark
  rw [A.filtration_smul]
  rfl

theorem PreservesMarks.symmetry (h : PreservesMarks A B f)
    (g : Discrete.PartitionProfile.Symmetry) (U : A.M.Sub I) :
    f.app ((A.action g).app U) = (B.action g).app (f.app U) := by
  refine (dense_marks A I).induction_on U (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  rw [Hom.app_eval,Hom.app_eval,Hom.app_eval,Hom.app_eval]
  exact congrArg (fun F' => w.eval (RingHom.id F) F') (funext fun p => by
    rw [act_mark,h,h,act_mark])

theorem PreservesDegrees.height (h : PreservesDegrees A B f) (x : A.M.Filtration) :
    A.height x = B.height (x.map f.subspaceHom) := by
  have e (z : A.M.Filtration) (a : ℝ) :
      A.boxDeg 0 (z.step a) = B.boxDeg 0 ((z.map f.subspaceHom).step a) := h 0 _
  unfold AdelicModel.height lovasz
  simp only [e,RealFiltration.map_zero]

theorem maps_power (f : A.M.Hom B.M) (x : A.M.Filtration) (I : Type) [Fintype I] :
    (x.pow I).map f.subspaceHom = Filtration.pow (x.map f.subspaceHom) I := by
  apply RealFiltration.ext
  intro a
  exact f.isLax.map_box (fun _ : I => x.step a)

theorem SamePairings.global (h : SamePairings A B f)
    (s : Finset (HeightOneSpectrum (𝓞 F))) (y : RealFiltration (A.M.Sub I))
    (x : HeightOneSpectrum (𝓞 F) → A.M.Filtration) :
    A.lattices.pair s y x =
      B.lattices.pair s (y.map f.subspaceHom) (fun w => (x w).map f.subspaceHom) := by
  unfold GlobalLattices.pair
  apply Finset.sum_congr rfl
  intro w _
  rw [h,maps_power]

theorem PreservesDegrees.adelic (h : PreservesDegrees A B f) (hp : SamePairings A B f)
    (s : Finset (HeightOneSpectrum (𝓞 F))) (l : I → ℝ)
    (x : HeightOneSpectrum (𝓞 F) → A.M.Filtration) (U : A.M.Sub I) :
    A.adelicDeg s l x U =
      B.adelicDeg s l (fun w => (x w).map f.subspaceHom) (f.app U) := by
  rw [AdelicModel.adelicDeg,AdelicModel.adelicDeg,h,SamePairings.global hp,
    RealFiltration.map_indicator]
  rfl

end HeightGeometry.Tower
