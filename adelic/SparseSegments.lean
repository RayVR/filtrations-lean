import IsolatedSegments
import SparseGeometry

/-!
# The segment integral as an attained gain with three terms per row

All extra columns have scores zero or one. Their addition
preserves both the two shifts and the upper bound on row size.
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
local notation "full" => (Real.log d * Fintype.card I)
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (Windows.input (AdelicModel.toGaussianModel A) s) t)
variable (B : AdelicModel F) (m : J → Mark)

local notation "τ(" t "," x "," y ")" =>
  (ite (0 < (t:ℝ)) (x*t) (y*t))
local notation "columns(" A "," m "," x "," y ")" =>
  (fun j => mark A (Prod.fst (m j),τ((Prod.snd (m j)),x,y)))
local notation "free₀" => (fun _ : I => ((0,0) : Mark))
local notation "twice₀(" m ")" => (Sum.elim (Sum.elim m free₀) free₀)
variable [DecidableEq I] {a b : 𝓞 F} {n : ℕ} [NeZero n]
  (ha : a ≠ 0) (u : divisor a v = n) (hb : b ∈ v.asIdeal^n)
  (away : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v →
    (a ≠ 0 ∧ divisor a w = 0) ∨ (b ≠ 0 ∧ divisor b w = 0))
local notation "q₀" => (withScalars p a b)
local notation "S(" A "," m ")" => (signedLoss A q₀ d twice₀(m))
local notation "score(" A "," m "," c "," e ")" =>
  (∫ t in Ioo (0:ℝ) 1, S(A,m) (c*t) (e*(1-t)))
variable {S : Set (𝓞 F)} (hs : 1 ∈ S) (gen : AddSubgroup.closure S = ⊤)

include ha u hb away hs gen in
theorem sparse_segment (depth : n ≤ orderAt d v)
    {c e : ℝ} (hc : 0 < c) (he : 0 < e) (nz : ∀ j, (m j).2 ≠ 0) :
    ∃ (X R : Type) (_ : Fintype X) (_ : Fintype R) (Q : Matrix R X (𝓞 F))
      (g : X → LocalPerm) (z : X → Vec), Function.Surjective Q.mulVec ∧ RowWidth S 3 Q ∧
      (∀ j, (z j).2 = 0 ∨ (z j).2 = 1) ∧
      ∀ (C : AdelicModel F) (l : ℕ+), n ≤ orderAt l v →
        sweepDeficit C Q l g z = score(C,m,c,e) := by
  obtain ⟨s,h,r⟩ := isolated_segments v p d m ha u hb away depth hc he nz
  obtain ⟨K,R,_,_,Q,g,z,o,w,l,k⟩ :=
    sparse_restriction q₀ (Windows.twice I s 1 1) hs gen zero_le_one
  refine ⟨K,R,inferInstance,inferInstance,Q,g,z,o,w,?_,fun C y hy => (k C y).trans (r C y hy)⟩
  intro j
  rcases l j with e|e|⟨(i|i)|i,e⟩
  · exact .inl e
  · exact .inr e
  · rw [e]
    exact h i
  · exact .inr e
  · exact .inr e

end HeightGeometry.Tower
