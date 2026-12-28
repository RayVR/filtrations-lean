import TwoShiftGeometry

/-!
# Measure an isolated prime contribution on a segment

Two free blocks represent the given prime power.
All larger moduli read the same quantity along the segment.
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

omit [DecidableEq I] in
theorem scaled_free (x y : ℝ) :
    Sub.box columns(A,twice₀(m),x,y) =
      withSpaces A I (Sub.box columns(A,m,x,y)) := by
  have e : columns(A,twice₀(m),x,y) =
      Sum.elim (Sum.elim columns(A,m,x,y) (fun _ : I => mark A (0,0)))
        (fun _ : I => mark A (0,0)) := by
    funext i
    rcases i with (i|i)|i
    · rfl
    · simp
    · simp
  rw [e,Sub.box_sum,Sub.box_sum]
  change ((Sub.box columns(A,m,x,y)).directSum (markedBox A free₀)).directSum
    (markedBox A free₀) = _
  rw [marked_free]
  rfl

include ha u hb away in
theorem isolated_segments (depth : n ≤ orderAt d v)
    {c e : ℝ} (hc : 0 < c) (he : 0 < e) (nz : ∀ j, (m j).2 ≠ 0) :
    ∃ s : J → Label, (∀ j, (s j).2 = 0 ∨ (s j).2 = 1) ∧
      ∀ (C : AdelicModel F) (l : ℕ+), n ≤ orderAt l v →
        (∫ t in (0:ℝ)..1, cappedCost C q₀ l hit(C,Windows.twice I s 1 1,t)) =
          score(C,m,c,e) := by
  obtain ⟨s,h,r⟩ := signed_rows (F := F) m c e hc he nz
  refine ⟨s,h,fun C l dep => ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have pos := And.intro (mul_pos hc ht.1) (mul_pos he (sub_pos.mpr ht.2))
  have top : hit(C,Windows.twice I s 1 1,t) = withSpaces C I hit(C,s,t) := by
    rw [Windows.twice,column_reference,column_reference,step_const,ite_eq_left ht.2.le]
    rfl
  dsimp only
  rw [signedLoss,ite_eq_left pos,scaled_free,top,column_labels,markedBox,funext (r C t),
    ← modular_expansion,augmented_onto C p _ ha,dim_top,
    isolated_length C v p l _ ha u hb away dep,isolated_length C v p d _ ha u hb away depth]

end HeightGeometry.Tower
