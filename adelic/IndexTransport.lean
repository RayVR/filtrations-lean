import ReesRow

/-!
# Transport of cut dimensions from the indices

An index is the missing rank of an image at depth n,
in units of length. To test an intersection, take the
same image once more with the test space as a summand.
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

variable (B : AdelicModel F) (f : A.M.Hom B.M)
  {I : Type} [Fintype I] {n : ℕ} [NeZero n]
local notation "L'" => (LocalLattices.toIntegralStructure (B.lattices v))
local notation "r" => (reduction L n)
local notation "r'" => (reduction L' n)

/-- All matrix indices at one prime and one depth agree. -/
def Indices (A : AdelicModel F) (v : HeightOneSpectrum (𝓞 F))
    (B : AdelicModel F) (f : A.M.Hom B.M) (n : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)) (U : A.M.Sub J),
    (A.lattices v).truncatedIndex p U n = (B.lattices v).truncatedIndex p (f.app U) n

variable {A v B f} (h : Indices A v B f n) {J : Type} [Fintype J]
include h

theorem Indices.maps (p : Matrix I J (𝓞 F)) (U : A.M.Sub J) :
    dim (((r).app U).map p) = dim (((r').app (f.app U)).map p) := by
  have eq := h p U
  change (L).truncatedIndex p U n = (L').truncatedIndex p (f.app U) n at eq
  rw [length_image,length_image,← f.app_map,f.dim_app] at eq
  exact sub_right_injective (mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0) eq)

theorem Indices.test (p : Matrix I J (𝓞 F)) (U : A.M.Sub J) (T : A.M.Sub I) :
    dim ((r).app T ⊓ ((r).app U).map p) =
    dim ((r').app (f.app T) ⊓ ((r').app (f.app U)).map p) := by
  classical
  have s := h.maps ((1 : Matrix I I (𝓞 F)).fromCols p) (T.directSum U)
  have a : f.app (T.directSum U) = (f.app T).directSum (f.app U) :=
    f.isLax.map_directSum _ _
  rw [a,reduced_sum,reduced_sum,Sub.map_one,Sub.map_one] at s
  have u := val_sup_add_val_inf ((r).app T) (((r).app U).map p)
  have w := val_sup_add_val_inf ((r').app (f.app T)) (((r').app (f.app U)).map p)
  have e : dim ((r).app T) = dim ((r').app (f.app T)) := by
    rw [Reduction.dim_app,Reduction.dim_app,f.dim_app]
  unfold dim at s e ⊢
  have q := h.maps p U
  unfold dim at q
  linarith only [u,w,s,e,q]

theorem Indices.rees (x : RealFiltration (A.M.Sub I)) (t : ℝ) (T : A.M.Sub I) :
    dim ((r).app T ⊓ ((L).reesFiltration x n).step t) =
      dim ((r').app (f.app T) ⊓ ((L').reesFiltration (x.map f.subspaceHom) n).step t) := by
  obtain ⟨J,g,U,p,u,w⟩ := rees_row A v B f (n := n) x t
  rw [u,w]
  exact h.test p U T

end HeightGeometry.Tower
