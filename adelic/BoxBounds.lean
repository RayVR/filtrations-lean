import DiagonalBoxes

/-!
# Upper and lower bounds from one unit-box degree

The input is a real box. Diagonal rescaling produces
a test on a new subspace in the same power. Its two
bounds differ by ε times the dimension.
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
variable [DecidableEq J]
local notation "M(" m ")" => (Matrix.diagonal (fun i : J => (m i:𝓞 F)))

theorem sandwich (h : IsDefinableFrom A.steps U)
    (l : J → ℝ) (m b : J → ℕ) (d : ℕ+) (t ε : ℝ)
    (inv : ∀ i, b i * m i = (d:ℕ))
    (above : ∀ i, (m i:ℝ) * (l i).exp ≤ Real.exp (t+ε))
    (below : ∀ i, (b i:ℝ) * Real.exp t ≤ d * (l i).exp) :
    let z := A.boxDeg 0 (U.map K(M(m))) - cost A M(m) U + t * dim U
    A.boxDeg l U ∈ Icc z (z + ε * dim U) := by
  intro z
  have eq : M(b) * M(m) = (d:𝓞 F) • (1 : Matrix J J (𝓞 F)) :=
    diagonal_inverse m b d inv
  obtain ⟨a,c,i,e⟩ := left_inverse A M(m) M(b) d eq U
  have x := push_scaled A M(m) 1 h a (l := l) (q := fun _ => t+ε) (fun j => by
    rw [diagonal_mass]
    simpa using above j)
  have y := push_scaled A M(b) d (h.map _) c (l := fun _ => t) (q := l) (fun j => by
    rw [diagonal_mass]
    exact below j)
  have u := cost_product A M(m) M(b) h c
  rw [eq,scalar_cost A d h] at u
  rw [AdelicModel.boxDeg_const (h.map _),e] at x y
  rw [i] at y
  rw [show ((1:ℕ+):ℕ) = 1 from rfl,Nat.cast_one,Real.log_one,zero_mul,sub_zero] at x
  unfold z
  constructor <;> linarith only [x,y,u]

end HeightGeometry.Tower
