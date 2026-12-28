import ReductionOperations
import DegreeTransport

/-!
# The local condition in the slope inequality

At a given prime, each test asks whether an integral
matrix sends the intersection of a reduced subspace and
a Rees step into another Rees step. The ranks of the
corresponding linear formulas decide that question.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable (B : AdelicModel F) (f : A.M.Hom B.M)
  {I : Type} [Fintype I] {n : ℕ} [NeZero n]
local notation "L'" => (LocalLattices.toIntegralStructure (B.lattices v))
local notation "r" => (reduction L n)
local notation "r'" => (reduction L' n)

local notation "R" => (adicQuotient (𝓞 F) P n)
local notation "R'" => (adicQuotient (𝓞 F) (LocalLattices.place (B.lattices v)) n)
variable {J H E T : Type} [Fintype J] [Fintype H] [Fintype E] [Fintype T]

variable {A B f}

theorem SamePairings.reesHom (h : SamePairings A B f) (S : A.M.Sub I)
    (x z : A.M.Filtration) (J : Type) [Fintype J] :
    (L).reesHom (κ := J) S x z =
      (L').reesHom (f.app S) (x.map f.subspaceHom) (z.map f.subspaceHom) := by
  apply Submodule.ext
  intro t
  simp only [PlaceModule.IntegralStructure.reesHom,Submodule.mem_iInf]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro a
  have e := of_reduction A v B f (n := k) S
  have b := of_rees A v B f (n := k) (x.pow I) a
  have c := of_rees A v B f (n := k) (z.pow J) a
  rw [maps_power] at b c
  exact (e.lattice b).2.hom c (SameTotals.indices v (SamePairings.totals h)) t

theorem unit_iff_slope_data :
    SameUnitValues A B ↔ ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧
      SamePairings A B f ∧ PreservesDegrees A B f ∧
      (∀ (s : Finset (HeightOneSpectrum (𝓞 F))) {J : Type} [Fintype J]
        (l : J → ℝ) (x : HeightOneSpectrum (𝓞 F) → A.M.Filtration) (S : A.M.Sub J),
        A.adelicDeg s l x S =
          B.adelicDeg s l (fun w => (x w).map f.subspaceHom) (f.app S)) ∧
      (∀ (w : HeightOneSpectrum (𝓞 F)) {I : Type} [Fintype I] (J : Type) [Fintype J]
        (S : A.M.Sub I) (x z : A.M.Filtration),
        (A.lattices w).reesHom (κ := J) S x z =
          (B.lattices w).reesHom (f.app S) (x.map f.subspaceHom) (z.map f.subspaceHom)) ∧
      ∀ x, A.height x = B.height (x.map f.subspaceHom) := by
  refine ⟨fun h => ?_,fun ⟨_,⟨hf,_,hd,_⟩,_⟩ => PreservesDegrees.values hd hf⟩
  obtain ⟨g,⟨hg,hp,hd⟩,_⟩ := unit_iff_geometry.mp h
  exact ⟨g,⟨hg,hp,hd,fun s _ _ => PreservesDegrees.adelic hd hp s,
    fun w _ _ J _ S x z => SamePairings.reesHom w hp S x z J,PreservesDegrees.height hd⟩,
    fun _ k => marks_unique k.1 hg⟩

end HeightGeometry.Tower
