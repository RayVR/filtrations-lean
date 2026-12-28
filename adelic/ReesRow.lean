import ScalarLayer
import SharedRow

/-!
# One integral matrix for a Rees cut

The matrix depends on the place and the depth.
Each summand uses one sample of the second argument.
The same matrix works in both adelic models.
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

theorem rees_image [DecidableEq I] (x : RealFiltration (A.M.Sub I)) (n : ℕ) [NeZero n]
    (t : ℝ) (a : ℕ → 𝓞 F) (ha : ∀ j, a j ≠ 0 ∧ divisor (a j) v = j) :
    ((L).reesFiltration x n).step t =
      (Finset.range n).sup fun j : ℕ =>
        (((L).reduction n).app (x.step (t - (-(n:ℝ)+j)))).map
          (a j • (1 : Matrix I I (𝓞 F))) := by
  rw [rees_convolution]
  apply Finset.sup_congr rfl
  intro j hj
  rw [scalar_layer A v (ha j).1 (ha j).2 (Finset.mem_range.mp hj).le,inf_comm]

theorem rees_row (x : RealFiltration (A.M.Sub I)) (t : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (U : A.M.Sub J) (p : Matrix I J (𝓞 F)),
      ((L).reesFiltration x n).step t = ((r).app U).map p ∧
      ((L').reesFiltration (x.map f.subspaceHom) n).step t = ((r').app (f.app U)).map p := by
  classical
  choose a ha using positive_order v
  obtain ⟨J,g,U,p,h,k⟩ := shared_row f r r'
    (fun j : ℕ => x.step (t - (-(n:ℝ)+j))) (fun j => a j • 1) n
  rw [rees_image A v x n t a ha,rees_image B v _ n t a ha]
  exact ⟨J,g,U,p,h.symm,k.symm⟩

end HeightGeometry.Tower
