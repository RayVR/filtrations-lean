import ThresholdQuadrant

/-!
# Encode two threshold scales with shifts zero and one

At time t in the open unit interval, the positive thresholds
are multiplied by a t. Negative thresholds are multiplied
by b (1 - t). Each scale is set by a separate column.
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
local notation "R(" A "," m "," x "," y ")" =>
  (modularRank A p d (Sub.box columns(A,m,x,y)))

variable (a b : ℝ)
local notation "S(" A "," m ")" => (signedLoss A p d m)
local notation "x₀(" a "," t ")" => (a*t)
local notation "y₀(" b "," t ")" => (b*(1-t))

theorem set_scale (x : PartitionProfile) (r : ℝ) (pos : 0 < r) :
    ∃ y : PartitionProfile, ∀ (A : AdelicModel F) (t : ℝ),
      (A.filtration y).step t = (A.filtration x).step (r*t) := by
  let c : ℝ≥0 := ⟨r⁻¹,(inv_pos.mpr pos).le⟩
  have h : c ≠ 0 := (show 0 < c from inv_pos.mpr pos).ne'
  refine ⟨c • x,fun A t => ?_⟩
  rw [A.filtration_nnreal_smul,RealFiltration.step_smul h,div_eq_inv_mul]
  change (A.filtration x).step (r⁻¹⁻¹*t) = _
  rw [inv_inv]

theorem signed_column (ha : 0 < a) (hb : 0 < b) (q : Mark) (nz : q.2 ≠ 0) :
    ∃ s : Label, (s.2 = 0 ∨ s.2 = 1) ∧ ∀ (A : AdelicModel F) (t : ℝ),
      mark A (s.1,t-s.2) = mark A (q.1,τ(q.2,x₀(a,t),y₀(b,t))) := by
  rcases lt_or_gt_of_ne nz with l|l
  · obtain ⟨y,e⟩ := set_scale (F := F) q.1 _ (mul_pos hb (neg_pos.mpr l))
    refine ⟨(y,1),.inr rfl,fun A t => ?_⟩
    simp only [mark,e,ite_eq_right (not_lt.mpr l.le)]
    ring_nf
  obtain ⟨y,e⟩ := set_scale (F := F) q.1 _ (mul_pos ha l)
  refine ⟨(y,0),.inl rfl,fun A t => ?_⟩
  simp only [mark,e,ite_eq_left l]
  ring_nf

omit [Fintype J] in
theorem signed_rows (ha : 0 < a) (hb : 0 < b) (nz : ∀ j, (m j).2 ≠ 0) :
    ∃ s : J → Label, (∀ j, (s j).2 = 0 ∨ (s j).2 = 1) ∧
      ∀ (A : AdelicModel F) (t : ℝ) (j : J),
        mark A ((s j).1,t-(s j).2) = columns(A,m,x₀(a,t),y₀(b,t)) j := by
  choose s r e using fun j => signed_column (F := F) a b ha hb (m j) (nz j)
  exact ⟨s,r,fun A t j => e j A t⟩

theorem loss_segments (ha : 0 < a) (hb : 0 < b) (nz : ∀ j, (m j).2 ≠ 0) :
    ∃ s : J → Label, (∀ j, (s j).2 = 0 ∨ (s j).2 = 1) ∧
      ∀ A : AdelicModel F,
        (∫ t in Ioo (0:ℝ) 1, S(A,m) (a*t) (b*(1-t))) =
          ∫ t in (0:ℝ)..1, full - modularRank A p d hit(A,s,t) := by
  obtain ⟨s,l,e⟩ := signed_rows (F := F) m a b ha hb nz
  refine ⟨s,l,fun A => ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have pos := And.intro (mul_pos ha ht.1) (mul_pos hb (sub_pos.mpr ht.2))
  dsimp only
  rw [signedLoss,ite_eq_left pos,column_labels,markedBox,funext (e A t)]

end HeightGeometry.Tower
