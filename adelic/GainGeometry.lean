import GainWindow

/-!
# Recovery from the maxima of the arithmetic gains

One number for each integral surjection determines all
sweeps. The converse even holds if the comparison
omits any test with an infinite or unattained supremum.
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

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (p : Matrix I J (𝓞 F)) (q : Matrix I H (𝓞 F)) (d : ℕ+)
  (U : A.M.Sub J) (V : A.M.Sub H)
open AdelicModel Tensor MeasureTheory
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
open Discrete Discrete.PartitionProfile Gaussian
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
variable (x : RealFiltration (A.M.Sub J)) (y : RealFiltration (A.M.Sub H))
  (g : J → LocalPerm) (z : J → Vec)
local notation "in₀(" A "," w ")" => (Windows.input (AdelicModel.toGaussianModel A) w)
variable (s : J → Label) {t : ℝ}
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (in₀(A,s)) t)
local notation "full" => (Real.log d * Fintype.card I)
variable {n : ℕ} [NeZero n]
local notation "X(" t ")" => hit(A,frames g z,t)
local notation "Y(" t ")" => hit(A,frames g (-z),(-t))
variable (onto : Function.Surjective p.mulVec) (τ : ℝ)
local notation "gen(" t ")" => (dim (Sub.map K(p) X(t) ⊓ Sub.map K(p) Y(t)))
local notation "score(" d "," t ")" => (cutValue A p p d X(t) Y(t))

def SameGains (A B : AdelicModel F) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)) (_ : Function.Surjective p.mulVec)
    (g : J → LocalPerm) (z : J → Vec), totalGain A p g z = totalGain B p g z

variable {A} {B : AdelicModel F}

theorem SameSweeps.gains (h : SameSweeps A B) : SameGains A B := by
  intro I J _ _ p _ g z
  unfold totalGain sweepGain
  simp only [h p _ g z]

theorem geometry_of_maxima
    (h : ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F))
      (_ : Function.Surjective p.mulVec) (g : J → LocalPerm) (z : J → Vec) (d : ℕ+),
      totalGain A p g z = ENNReal.ofReal (sweepGain A p g z d d) →
      totalGain B p g z = ENNReal.ofReal (sweepGain B p g z d d) →
      totalGain A p g z = totalGain B p g z) :
    ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f := by
  apply geometry_from_products
  intro w
  apply ranks_from_windows
  intro I J _ _ p s n _
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨K,R,_,_,Q,g,z,d,o,u⟩ := window_maximum w p s (n := n) (show t ≤ (0:ℝ) from le_of_lt ht)
  obtain ⟨la,ea,ma⟩ := u A
  obtain ⟨lb,eb,mb⟩ := u B
  have e := h Q o g z d (by rw [ea,ma]) (by rw [eb,mb])
  rw [ma,mb] at e
  exact (ENNReal.ofReal_eq_ofReal_iff la lb).mp e

theorem gains_iff_geometry :
    SameGains A B ↔ ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f :=
  ⟨fun h => geometry_of_maxima fun p o g z _ _ _ => h p o g z,
    fun h => SameSweeps.gains (sweeps_iff_geometry.mpr h)⟩

theorem gains_iff_sweeps : SameGains A B ↔ SameSweeps A B :=
  gains_iff_geometry.trans sweeps_iff_geometry.symm

end HeightGeometry.Tower
